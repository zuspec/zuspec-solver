"""
walk.py -- an ``ScSolveProblem``'s constraints, translated for a solver.

The scenario IR carries constraints as backend-neutral :class:`~zuspec.ir.core.
constraint.Constraint` items wrapping Layer-0 :class:`~zuspec.ir.core.expr.Expr`
trees. :class:`ProblemTranslator` walks them once and hands each solver
construct to a *sink* (:mod:`.sink`): the dv-solve growable builder, which
``finalize()``s to a relocatable ``SolveProblem`` blob, or anything else with the
same methods (a C-source sink spells the same calls as ``dvs_builder_*`` text).
The walk decides the encoding; a sink only records it. So there is one coverage
and one refusal list, whichever backend asks: a construct the solver cannot take
raises :class:`~.errors.TranslateError`, never a dropped constraint.

The walk was be-bc's ``lower/constraints.py``; be-bc's ``build_solve_blob`` now
calls :func:`zuspec.solver.translate.build_solve_blob`.

**Var/slot mapping.** A constraint names a field by its object storage *slot* (its
full-field index -- ``ExprRefField.index``, the same index procedural ``LD_FIELD``/
``ST_FIELD`` use), while the solver problem numbers variables by ``var_id`` (the
rand-only enumeration). These differ when non-rand fields are interleaved among the
rand fields. ``ScSolveVar.slot`` carries the object slot (``-1`` => the rand-only
layout where slot == var_id); we ``add_var(var_id)``, resolve a field reference via
``slot -> var_id``, and emit write-back ``{slot: var_id}``. A field reference whose
slot is not a declared rand var is rejected.

**Scope (M1).** ``ConstraintExpr`` over: arithmetic/bitwise/shift ``ExprBin``,
relational + logical ops, ``ExprUnary``, ``ExprBool``, chained ``ExprCompare``,
and ``ExprIn`` over ``ExprRange``/``ExprRangeList`` (including *disjoint* range
unions, via the native ``EXPR_IN_RANGES`` primitive). Disjunctions (``||``) work
too: an OR of simple comparisons folds to a native OR, and an OR that contains a
bounded range is reduced to one variable's interval union (``EXPR_IN_RANGES``),
since the solver does not propagate OR-of-ranges directly. A range disjunction
that spans *several* variables (``f0 in [..] || f1 in [..]``) is encoded with one
boolean *selector* per disjunct: ``(∨ s_i)`` plus ``s_i -> D_i`` clauses (a sound
half-reification using only OR-of-comparisons). ``ConstraintImplies``
(``A -> { body }``) and ``ConstraintIfElse`` (``if (c) {..} else {..}``) lower via
the clausal encoding ``!A || consequent`` -- one OR-of-comparisons clause per
consequent atom, a range splitting into two -- because ``expr_ite`` is not reliably
propagated by this solver. A conditional VALUE (``ExprIfExp``, ``c ? a : b``)
is another matter: it lowers to ``expr_ite``, which the solver bounds by both
branches while ``c`` is open. A cast (``ExprCast``, ``(bit[64])x``) lowers to the
solver's ``expr_cast``, whose sizing is the LRM's assignment-like context; a
cast to ``bool`` is ``x != 0``. ``ConstraintDist`` lowers to the native ``add_dist``
(weighted value distribution). ``ConstraintSoft`` lowers to the native
``add_soft_constraint``: the solver relaxes (drops) a soft only when it conflicts
with the hard system, never violating a hard constraint; on a conflict between
softs the lower ``rank`` (on a tie, the earlier one) is dropped first.
``ConstraintForeach`` (``foreach (arr[i]) { body }``) is unrolled over the rand
array's elements -- each element is its own solver var (the problem's ``arrays``
map records base slot -> element slots), and every ``arr[<const>]`` subscript
resolves to that element's field. A subscript of an *integer* (a rand var, or
an element of a rand array or list) is a bit or part select (LRM 8.6.1),
lowered to the solver's ``expr_extract``: ``x[hi:lo]`` is ``hi-lo+1`` bits,
unsigned, its bounds constant; ``x[i]`` one bit, by a constant or a run-time
index (a shift truncated to one bit). ``ConstraintUnique`` (``unique { a, b, c }``)
lowers to the native ``add_all_different`` when the items are distinct vars that
fit the propagator's 16-var watch limit, else to pairwise ``!=``.
``ConstraintSolveBefore`` (``solve a before b``) is accepted and dropped: it is a
distribution-only ordering hint and dv-solve has no ordering input, so honouring it
is impossible and skipping it is sound (all hard constraints still hold).
Unsupported nodes are rejected cleanly.
"""
from __future__ import annotations

import dataclasses as _dc
from typing import Dict, Tuple

from zuspec.ir.core import expr as E
from zuspec.ir.core import constraint as C
from zuspec.ir.core import scenario as SC
from zuspec.ir.core.expr_phase2 import ExprIfExp as _IfExpP2
from zuspec.ir.core.expr_phase2 import ExprList as _ListP2

from .errors import TranslateError

_MASK64 = (1 << 64) - 1
_INT64_MAX = (1 << 63) - 1
_INT64_MIN = -(1 << 63)

# ir-core BinOp -> dv-solve BIN_* code.
#
# `NotEq` used to be missing here, expanded by `_binary` into `(a<b) | (a>b)`
# under the comment "BIN_NEQ is buggy in the native solver". No such bug is
# reachable: dv-solve's own copy of the same workaround was removed after
# verifying BIN_NEQ against the pre-change library (its G12), and the shapes
# THIS file can emit it in -- var-var, against a constant, against an arithmetic
# result, under AND, as an OR leaf, and pairwise for an all-different -- were
# each checked here, including the narrowed cases where a NEQ that propagated
# nothing would surface as a false unsat rather than a wrong value.
_BINOP: Dict[E.BinOp, int] = {
    E.BinOp.Add: 0, E.BinOp.Sub: 1, E.BinOp.Mult: 2, E.BinOp.Div: 3,
    E.BinOp.Mod: 4, E.BinOp.FloorDiv: 3,
    E.BinOp.BitAnd: 5, E.BinOp.BitOr: 6, E.BinOp.BitXor: 7,
    E.BinOp.LShift: 8, E.BinOp.RShift: 9,
    E.BinOp.Eq: 10, E.BinOp.NotEq: 11,
    E.BinOp.Lt: 12, E.BinOp.LtE: 13, E.BinOp.Gt: 14, E.BinOp.GtE: 15,
    E.BinOp.And: 16, E.BinOp.Or: 17,
}
# ir-core CmpOp -> ir-core BinOp (so ExprCompare chains reuse the ExprBin path).
_CMP_TO_BIN: Dict[E.CmpOp, E.BinOp] = {
    E.CmpOp.Eq: E.BinOp.Eq, E.CmpOp.NotEq: E.BinOp.NotEq, E.CmpOp.Lt: E.BinOp.Lt,
    E.CmpOp.LtE: E.BinOp.LtE, E.CmpOp.Gt: E.BinOp.Gt, E.CmpOp.GtE: E.BinOp.GtE,
}
_UNOP: Dict[E.UnaryOp, int] = {
    E.UnaryOp.USub: 0,   # UN_NEG
    E.UnaryOp.Not: 1,    # UN_NOT
    E.UnaryOp.Invert: 2, # UN_INVERT
}

# dv-solve BIN_* used directly (kept in sync with dv_solve.problem).
_BIN_LT, _BIN_GT, _BIN_AND, _BIN_OR = 12, 14, 16, 17
# dv-solve's bitwise OR (a reduction's fold) and its VAR_STATE kind.
_BIN_BOR, _VAR_STATE, _VAR_RAND = 6, 3, 0


_ZERO = E.ExprConstant(value=0)
# Soft ranks that keep distinct dv-solve priorities (a u32: rank in the high
# bits, a tie-break among equal ranks in the low 8).
_SOFT_RANKS = 1 << 16

#: Clauses a consequent's disjunction of conjunctions may distribute into.
_MAX_CNF_CLAUSES = 64


def _is_value(e) -> bool:
    """Is *e* a value rather than a condition built of comparisons and
    logical operators? As a condition, a value (a `bool` attribute) holds
    when it is nonzero."""
    if isinstance(e, E.ExprBin):
        return e.op not in _CMP_BINOPS and e.op not in (E.BinOp.And, E.BinOp.Or)
    if isinstance(e, E.ExprUnary):
        return e.op is not E.UnaryOp.Not
    return not isinstance(e, (E.ExprBool, E.ExprCompare, E.ExprIn, E.ExprCall))


def _through_comp(e) -> bool:
    """Is *e* a path through an action's ``comp`` (``comp.a.f``)?"""
    while isinstance(e, (E.ExprAttribute, E.ExprSubscript)):
        if (isinstance(e, E.ExprAttribute) and e.attr == "comp"
                and isinstance(e.value, (E.TypeExprRefSelf, E.TypeExprRefTraversed))):
            return True
        e = e.value
    return False


def _var_domain(v: SC.ScSolveVar) -> Tuple[int, int]:
    """[lo, hi] for a rand var from its width/signedness, clamped to int64."""
    w = v.width if v.width and v.width > 0 else 32
    if v.signed:
        lo, hi = -(1 << (w - 1)), (1 << (w - 1)) - 1
    else:
        lo, hi = 0, (1 << w) - 1
    return max(lo, _INT64_MIN), min(hi, _INT64_MAX)


def _cast_type(dt) -> Tuple[str, int, bool]:
    """(kind, width, signed) of a cast's target type. An enum is its
    underlying type (32-bit signed, as bc holds it); anything that is not an
    integer, ``bool`` or enum is refused."""
    cn = type(dt).__name__
    if cn == "DataTypeInt":
        if getattr(dt, "name", None) == "bool":
            return "bool", 1, False
        bits = getattr(dt, "bits", None)
        if bits is None or bits <= 0:
            bits = 32
        if bits > 64:
            raise TranslateError("a cast to %d bits exceeds the solver's 64" % bits)
        return "int", bits, bool(getattr(dt, "signed", False))
    if cn == "DataTypeEnum":
        return "enum", 32, True
    raise TranslateError("a cast to %s in a constraint is not supported"
                         % (getattr(dt, "name", None) or cn))


def slot_of(v: SC.ScSolveVar) -> int:
    """A rand var's object storage slot: its explicit ``slot`` or (unset) var_id.

    Constraints (and procedural code) address a field by its *full-field* index; the
    frontend records that as ``ScSolveVar.slot``. ``slot == -1`` means the rand-only
    layout where slot coincides with ``var_id``.
    """
    return v.slot if getattr(v, "slot", -1) is not None and v.slot >= 0 else v.var_id


# Comparison BinOps + the op you get by swapping the operands (`c < x` == `x > c`).
_CMP_BINOPS = frozenset((E.BinOp.Eq, E.BinOp.NotEq, E.BinOp.Lt, E.BinOp.LtE,
                         E.BinOp.Gt, E.BinOp.GtE))
_MIRROR = {E.BinOp.Lt: E.BinOp.Gt, E.BinOp.Gt: E.BinOp.Lt,
           E.BinOp.LtE: E.BinOp.GtE, E.BinOp.GtE: E.BinOp.LtE,
           E.BinOp.Eq: E.BinOp.Eq, E.BinOp.NotEq: E.BinOp.NotEq}


def _loc(e):
    """The source location of *e*, or of the nearest node under it that has
    one (a synthesized node may carry none)."""
    while e is not None:
        loc = getattr(e, "loc", None)
        if loc is not None:
            return loc
        e = getattr(e, "value", None)
    return None


def _const_int(e):
    """The integer value of an ``ExprConstant`` node, else ``None``."""
    if isinstance(e, E.ExprConstant) and isinstance(e.value, (int, bool)):
        return int(e.value)
    return None


def _eval_const_int(e):
    """Fold a constant integer expression (``ExprConstant`` or ``+``/``-``/``*`` of
    constants), else ``None``. Used to resolve array subscript indices such as
    ``i + 1`` after the foreach index variable has been substituted."""
    v = _const_int(e)
    if v is not None:
        return v
    if isinstance(e, E.ExprBin):
        l = _eval_const_int(e.lhs)
        r = _eval_const_int(e.rhs)
        if l is None or r is None:
            return None
        if e.op is E.BinOp.Add:
            return l + r
        if e.op is E.BinOp.Sub:
            return l - r
        if e.op is E.BinOp.Mult:
            return l * r
    if isinstance(e, E.ExprUnary) and e.op is E.UnaryOp.USub:
        v = _eval_const_int(e.operand)
        return None if v is None else -v
    return None


def _iv_intersect(a, b):
    """Intersection of two interval lists (inclusive integer [lo, hi])."""
    out = []
    for l1, h1 in a:
        for l2, h2 in b:
            lo, hi = max(l1, l2), min(h1, h2)
            if lo <= hi:
                out.append((lo, hi))
    return out


def _is_or(e: E.Expr) -> bool:
    """True for a boolean-OR node (either the binary or the n-ary form)."""
    return ((isinstance(e, E.ExprBin) and e.op is E.BinOp.Or)
            or (isinstance(e, E.ExprBool) and e.op is E.BoolOp.Or))


def _cmp_intervals(op: E.BinOp, c: int, lo: int, hi: int):
    """Intervals within domain [lo, hi] satisfying ``var <op> c``."""
    if op is E.BinOp.Eq:
        return [(c, c)]
    if op is E.BinOp.NotEq:
        return [(lo, c - 1), (c + 1, hi)]
    if op is E.BinOp.Lt:
        return [(lo, c - 1)]
    if op is E.BinOp.LtE:
        return [(lo, c)]
    if op is E.BinOp.Gt:
        return [(c + 1, hi)]
    if op is E.BinOp.GtE:
        return [(c, hi)]
    return []


class ProblemTranslator:
    """Fills one sink (:class:`~.sink.Sink`) from a scenario ``ScSolveProblem``.

    Declares the problem's variables on construction; :meth:`add_constraint`
    then translates one constraint item. The caller owns the sink: it
    finalizes and releases it.
    """

    def __init__(self, problem: SC.ScSolveProblem, sink):
        self._sink = sink
        # A constraint names a field by its object slot (ExprRefField.index); map that
        # to the solver var_id we declare it under. add_var uses var_id.
        self._slot_to_vid = {}
        self._var_by_id = {}
        # Soft constraints are relaxed lowest-preference-first. dv-solve drops the
        # assumption with the *highest* priority value first, so the soft that
        # PSS ranks highest (``ConstraintSoft.rank``; on a tie, the later one in
        # the list) gets the lowest priority value and is dropped last. The value
        # follows the rank itself, not its place in this problem: a cone solve
        # composes one blob per constraint (be-bc activation ``blob``), so softs
        # compiled apart must still compare. Only top-level softs are ranked;
        # one nested in another constraint is refused.
        softs = [c for c in problem.constraints if isinstance(c, C.ConstraintSoft)]
        self._soft_priority = {}
        for i, c in enumerate(softs):
            later_ties = sum(1 for d in softs[i + 1:] if d.rank == c.rank)
            self._soft_priority[id(c)] = (
                (_SOFT_RANKS - 1 - min(max(c.rank, 0), _SOFT_RANKS - 1)) << 8
                | min(later_ties, 255))
        # array field slot -> ordered element object slots (for foreach / subscript).
        self._arrays = {int(base): list(elems)
                        for base, elems in (problem.arrays or {}).items()}
        for v in problem.vars:
            lo, hi = _var_domain(v)
            self._sink.add_var(v.var_id, v.width or 32, bool(v.signed), lo, hi)
            self._slot_to_vid[slot_of(v)] = v.var_id
            self._var_by_id[v.var_id] = v
        # A collection the constraints read: object slot -> array id. With
        # arrays the problem is solved by dv-solve's handle, which takes the
        # input scalars as state vars. A `rand list`'s elements are solved
        # (F6.10e); its length is still the list's own.
        self._slot_to_array = {}
        # array id -> its elements' (width, signed): what a select of one reads.
        self._array_type = {}
        for a in getattr(problem, "input_arrays", None) or []:
            self._sink.add_array(a.array_id, a.width or 32, bool(a.signed),
                                 _VAR_RAND if getattr(a, "rand", False) else _VAR_STATE)
            self._slot_to_array[a.slot] = a.array_id
            self._array_type[a.array_id] = (a.width or 32, bool(a.signed))
        if self._slot_to_array:
            for v in problem.vars:
                if getattr(v, "input", False):
                    self._sink.set_var_kind(v.var_id, _VAR_STATE)
        # The location of the constraint item being lowered: where a refusal
        # points when the expression it refuses carries none.
        self._con_loc = None
        # The next free loop level of a reduction (`x in l`) or foreach.
        self._level = 0
        # A foreach index over an array -> its loop level.
        self._loop_vars = {}
        # Auxiliary selector vars (for cross-variable range disjunction) are declared
        # with var_ids beyond every problem var so they never collide and are never
        # written back (writeback covers only problem.vars slots).
        self._next_aux_vid = max((v.var_id for v in problem.vars), default=-1) + 1

    # -- top level --------------------------------------------------------- #

    def add(self, expr: E.Expr) -> None:
        """Add a boolean constraint, splitting a top-level conjunction."""
        if isinstance(expr, E.ExprBin) and expr.op is E.BinOp.And:
            self.add(expr.lhs)
            self.add(expr.rhs)
            return
        if isinstance(expr, E.ExprBool) and expr.op is E.BoolOp.And:
            for v in expr.values:
                self.add(v)
            return
        # A disjunction whose ranges span more than one variable can't be a single
        # native OR (dv-solve doesn't propagate OR-of-ranges) nor one variable's
        # interval union. Encode it with per-disjunct boolean selectors instead.
        if _is_or(expr):
            disjuncts = self._disjuncts(expr)
            if self._needs_selector_disjunction(disjuncts):
                if self._loop_vars:
                    # One selector var cannot choose per element.
                    raise TranslateError(
                        "a disjunction of ranges inside a foreach over a list "
                        "is not supported yet")
                self._add_selector_disjunction(disjuncts)
                return
        self._sink.add_constraint(self._expr(expr))

    # -- expression translation ------------------------------------------- #

    def _expr(self, e: E.Expr) -> int:
        sp = self._sink
        if isinstance(e, E.ExprConstant):
            v = e.value
            if not isinstance(v, (int, bool)):
                raise TranslateError("non-integer constant %r in a constraint" % (v,))
            pattern = int(v) & _MASK64 if int(v) >= 0 else int(v)
            if isinstance(v, bool):
                return sp.expr_const(pattern)
            # The literal's own type (Table 21) sizes the context it is
            # compared or combined in: `x < 0x10` with a signed x is an
            # unsigned comparison, `x < 16` a signed one. An `int` that the
            # solver's unsized constant already types as int is left unsized.
            w, signed = E.int_literal_type(e)
            if (w, signed) == (32, True):
                return sp.expr_const(pattern)
            if w > 64:
                raise TranslateError("constant %d needs more than 64 bits" % v)
            return sp.expr_const(pattern, is_signed=signed, width=w)
        if isinstance(e, E.ExprRefField):
            # e.index is the object field slot; map it to the solver var_id.
            if e.index in self._slot_to_array:
                raise TranslateError(
                    "a list is read in a constraint other than by `in` or size()")
            if e.index not in self._slot_to_vid:
                raise TranslateError(
                    "constraint references field slot %d, which is not a declared "
                    "rand var" % e.index)
            return sp.expr_var(self._slot_to_vid[e.index])
        if isinstance(e, E.ExprBin):
            if e.op is E.BinOp.Or:
                return self._or(self._disjuncts(e))
            return self._binary(e.op, e.lhs, e.rhs)
        if isinstance(e, E.ExprUnary):
            if e.op is E.UnaryOp.UAdd:
                return self._expr(e.operand)
            if e.op not in _UNOP:
                raise TranslateError("unsupported unary op %s" % e.op.name)
            return sp.expr_unary(_UNOP[e.op], self._expr(e.operand))
        if isinstance(e, E.ExprBool):
            if e.op is E.BoolOp.Or:
                return self._or(self._disjuncts(e))
            return self._fold(_BIN_AND, [self._expr(v) for v in e.values])
        if isinstance(e, E.ExprCompare):
            return self._compare(e)
        if isinstance(e, E.ExprIn):
            return self._in(e)
        if isinstance(e, E.ExprRefLocal) and e.name in self._loop_vars:
            return sp.expr_loop_index(self._loop_vars[e.name])
        if isinstance(e, E.ExprSubscript):
            if isinstance(e.slice, E.ExprSlice):
                return self._part_select(e)
            aid = self._array_of(e.value)
            if aid is not None:
                # `l[i]` of a list: the element at that index, read or solved.
                return sp.expr_elem(aid, self._expr(e.slice))
            if self._is_rand_array(e.value):
                # A constant-index array access -> the element's own solver var.
                return self._expr(self._resolve_subscript(e.value, e.slice))
            if self._int_type(e.value) is not None:
                return self._bit_select(e)
            return self._expr(self._resolve_subscript(e.value, e.slice))
        if isinstance(e, (E.ExprIfExp, _IfExpP2)):
            # A conditional VALUE (`c ? a : b`). The solver bounds it by both
            # branches while c is open and narrows c from it, which the
            # clausal encoding used for implications does not.
            return sp.expr_ite(self._expr(e.test), self._expr(e.body),
                               self._expr(e.orelse))
        if isinstance(e, E.ExprCast):
            return self._cast(e)
        if (isinstance(e, E.ExprCall) and not e.args and isinstance(e.func, E.ExprAttribute)
                and e.func.attr == "size" and self._array_of(e.func.value) is not None):
            # `l.size()`: the input array's length, a 32-bit signed int.
            return sp.expr_array_size(self._array_of(e.func.value))
        if _through_comp(e):
            raise TranslateError(
                "a constraint reading a component attribute (comp.%s) is not "
                "supported yet" % e.attr)
        raise TranslateError("unsupported constraint expression %s" % type(e).__name__)

    # -- bit and part selects (LRM 8.6.1) ---------------------------------- #
    #
    # `x[3]` and `x[31:28]` reach the IR as an ExprSubscript, the node an array
    # index uses too. Which one it is depends on the type of what is
    # subscripted: a subscript of a rand array or list is an element, of an
    # integer a select of its bits. A part select is unsigned and `hi-lo+1`
    # bits wide, a bit select one bit (Table 21); dv-solve's EXPR_EXTRACT is
    # exactly that, so a select with constant bounds is one extract.

    def _is_rand_array(self, e: E.Expr) -> bool:
        return isinstance(e, E.ExprRefField) and e.index in self._arrays

    def _int_type(self, e: E.Expr):
        """``(width, signed)`` of the integer *e*, when *e* is one this walk
        can type -- a rand var, an element of a rand array or list, or a
        choice among such (``arr[i]`` by a run-time index) -- else None."""
        if isinstance(e, E.ExprRefField):
            if e.index in self._arrays or e.index in self._slot_to_array:
                return None
            vid = self._slot_to_vid.get(e.index)
            if vid is None:
                return None
            v = self._var_by_id[vid]
            return (v.width if v.width and v.width > 0 else 32, bool(v.signed))
        if isinstance(e, E.ExprSubscript) and not isinstance(e.slice, E.ExprSlice):
            aid = self._array_of(e.value)
            if aid is not None:
                return self._array_type.get(aid)
            if self._is_rand_array(e.value):
                k = _eval_const_int(e.slice)
                elems = self._arrays[e.value.index]
                if k is not None and 0 <= k < len(elems):
                    return self._int_type(
                        E.ExprRefField(base=e.value.base, index=elems[k]))
            return None
        if isinstance(e, (E.ExprIfExp, _IfExpP2)):
            a, b = self._int_type(e.body), self._int_type(e.orelse)
            if a is not None and a == b:
                return a
        return None

    def _where(self, e: E.Expr):
        return _loc(e) or self._con_loc

    def _select_base(self, e: E.ExprSubscript, what: str):
        t = self._int_type(e.value)
        if t is None:
            raise TranslateError(
                "a %s of %s in a constraint is not supported (want a rand "
                "integer field or an element of a rand array)"
                % (what, type(e.value).__name__), loc=self._where(e))
        return t

    def _part_select(self, e: E.ExprSubscript) -> int:
        """``x[hi:lo]``: bits ``hi`` down to ``lo`` of ``x``, unsigned."""
        width, _ = self._select_base(e, "part select")
        hi, lo = _eval_const_int(e.slice.upper), _eval_const_int(e.slice.lower)
        if hi is None or lo is None:
            raise TranslateError(
                "a part select's bounds must be constant expressions "
                "(LRM 8.6.1)", loc=self._where(e))
        if lo < 0 or hi < lo or hi >= width:
            raise TranslateError(
                "part select [%d:%d] is outside a %d-bit value" % (hi, lo, width),
                loc=self._where(e))
        return self._sink.expr_extract(self._expr(e.value), hi, lo)

    def _bit_select(self, e: E.ExprSubscript) -> int:
        """``x[i]``: bit ``i`` of ``x``, a 1-bit unsigned value. A run-time
        index shifts the bit down and truncates to one bit."""
        width, _ = self._select_base(e, "bit select")
        k = _eval_const_int(e.slice)
        v = self._expr(e.value)
        if k is not None:
            if not 0 <= k < width:
                raise TranslateError(
                    "bit select [%d] is outside a %d-bit value" % (k, width),
                    loc=self._where(e))
            return self._sink.expr_extract(v, k, k)
        shifted = self._sink.expr_binary(_BINOP[E.BinOp.RShift], v,
                                         self._expr(e.slice))
        return self._sink.expr_cast(shifted, 1, False)

    def _cast(self, e: E.ExprCast) -> int:
        """`(T)x` (7.12): the solver's cast, whose sizing is the LRM's
        assignment-like context (8.7.2) -- a wider T widens x's evaluation,
        so `(bit[64])a * (bit[64])b` does not wrap at 32 bits -- after which
        the value is truncated or extended to T and read at T's signedness.
        An enum T is its underlying type: the field's domain, not the cast,
        is what keeps a value a member (7.12.1 e). A bool T is `x != 0`
        (7.12.1 b)."""
        if e.target_type is None:
            raise TranslateError("a (void) cast has no value in a constraint")
        kind, width, signed = _cast_type(e.target_type)
        v = self._expr(e.value)
        if kind == "bool":
            return self._sink.expr_binary(_BINOP[E.BinOp.NotEq], v, self._sink.expr_const(0))
        return self._sink.expr_cast(v, width, signed)

    def _binary(self, op: E.BinOp, lhs: E.Expr, rhs: E.Expr) -> int:
        sp = self._sink
        if (op is E.BinOp.Exp and isinstance(lhs, E.ExprConstant)
                and isinstance(rhs, E.ExprConstant)
                and isinstance(lhs.value, int) and isinstance(rhs.value, int)
                and rhs.value >= 0):
            # a constant power, such as addr_claim_s's `64'd2**k` alignments
            return self._expr(E.ExprConstant(value=lhs.value ** rhs.value,
                                             width=lhs.width,
                                             signed=lhs.signed))
        if op is E.BinOp.Exp:
            # `x ** k` (8.5.1) with a constant k: x * x * ... * x, k times
            if (not isinstance(rhs, E.ExprConstant) or not isinstance(rhs.value, int)
                    or not 0 <= rhs.value <= 64):
                raise TranslateError(
                    "`**` in a constraint needs a constant exponent from 0 to 64")
            if rhs.value == 0:
                return sp.expr_const(1)
            base = self._expr(lhs)
            return self._fold(_BINOP[E.BinOp.Mult], [base] * rhs.value)
        if op not in _BINOP:
            raise TranslateError("unsupported binary op %s" % op.name)
        return sp.expr_binary(_BINOP[op], self._expr(lhs), self._expr(rhs))

    def _compare(self, e: E.ExprCompare) -> int:
        # a op0 b op1 c ... == (a op0 b) AND (b op1 c) AND ...
        operands = [e.left] + list(e.comparators)
        terms = []
        for i, op in enumerate(e.ops):
            if op not in _CMP_TO_BIN:
                raise TranslateError("unsupported comparison op %s" % op.name)
            terms.append(self._binary(_CMP_TO_BIN[op], operands[i], operands[i + 1]))
        return self._fold(_BIN_AND, terms)

    def _in(self, e: E.ExprIn) -> int:
        # Set membership. Encodings, chosen for what the native solver actually
        # propagates (verified): a single range -> expr_in_range; a single value ->
        # equality; a disjunction of pure values -> OR of equalities; and any union
        # that includes a true range -> the native EXPR_IN_RANGES primitive (OR of
        # expr_in_range / expr_in_set are NOT enforced, so we do not use them here).
        val = self._expr(e.value)
        aid = self._array_of(e.container)
        if aid is not None:
            # `x in l`: x equals some element (SV `inside {arr}`); an empty
            # list holds no value, so the constraint fails.
            level = self._level
            self._level += 1
            try:
                elem = self._sink.expr_elem(aid, self._sink.expr_loop_index(level))
                eq = self._sink.expr_binary(_BINOP[E.BinOp.Eq], val, elem)
            finally:
                self._level -= 1
            return self._sink.expr_reduce(_BIN_BOR, aid, level, eq)
        ranges = self._ranges(e.container)
        if not ranges:
            raise TranslateError("empty membership set in a constraint")

        if len(ranges) == 1:
            lo, hi = ranges[0]
            if hi is None:
                return self._sink.expr_binary(_BINOP[E.BinOp.Eq], val, self._expr(lo))
            return self._sink.expr_in_range(val, self._expr(lo), self._expr(hi))

        if not any(hi is not None for _, hi in ranges):
            terms = [self._sink.expr_binary(_BINOP[E.BinOp.Eq], val, self._expr(lo))
                     for lo, _ in ranges]
            return self._fold(_BIN_OR, terms)

        # Union of ranges (and/or values): each value folds to a degenerate [v, v].
        pairs = []
        for lo, hi in ranges:
            lo_ref = self._expr(lo)
            pairs.append((lo_ref, lo_ref if hi is None else self._expr(hi)))
        return self._sink.expr_in_ranges(val, pairs)

    def _array_of(self, e: E.Expr):
        """The array id of the input collection *e* names, or None."""
        if isinstance(e, E.ExprRefField) and isinstance(e.base, E.TypeExprRefSelf):
            return self._slot_to_array.get(e.index)
        return None

    def _ranges(self, container: E.Expr):
        if isinstance(container, E.ExprRange):
            return [(container.lower, container.upper)]
        if isinstance(container, E.ExprRangeList):
            return [(r.lower, r.upper) for r in container.ranges]
        if isinstance(container, _ListP2):
            # `x in {a - 1, a, a + 1}`: a set of expressions, each one value.
            return [(v, None) for v in container.elts]
        raise TranslateError(
            "unsupported membership container %s (want ExprRange/ExprRangeList)"
            % type(container).__name__)

    def _fold(self, code: int, terms) -> int:
        if not terms:
            raise TranslateError("empty operand list for a boolean fold")
        acc = terms[0]
        for t in terms[1:]:
            acc = self._sink.expr_binary(code, acc, t)
        return acc

    # -- disjunction ------------------------------------------------------- #

    def _disjuncts(self, e: E.Expr):
        """Flatten a (possibly nested) OR into its list of disjunct exprs."""
        out = []
        stack = [e]
        while stack:
            x = stack.pop()
            if isinstance(x, E.ExprBin) and x.op is E.BinOp.Or:
                stack.extend((x.rhs, x.lhs))
            elif isinstance(x, E.ExprBool) and x.op is E.BoolOp.Or:
                stack.extend(reversed(x.values))
            else:
                out.append(x)
        return out

    def _or(self, disjuncts) -> int:
        # The native solver enforces an OR of *simple comparisons* but NOT an OR that
        # contains a bounded range (a range is `x>=lo && x<=hi`, and OR-of-AND /
        # OR-of-in_range are not propagated -- verified). So if any disjunct is a
        # bounded range, reduce the whole disjunction to a single variable's interval
        # union and emit the native EXPR_IN_RANGES primitive; otherwise fold a plain OR.
        if any(self._is_bounded_range(d) for d in disjuncts):
            vid = None
            intervals = []
            for d in disjuncts:
                r = self._single_var_ranges(d)
                if r is None or (vid is not None and r[0] != vid):
                    # A cross-variable range disjunction is handled at the top level
                    # via boolean selectors (see add()/_add_selector_disjunction); it
                    # cannot be reduced to a single expr ref here, so nesting one
                    # inside a larger expression is unsupported.
                    raise TranslateError(
                        "cross-variable range disjunction nested inside another "
                        "expression is unsupported; lift it to a top-level constraint")
                vid = r[0]
                intervals += r[1]
            if not intervals:
                raise TranslateError("disjunction reduces to an empty value set")
            sp = self._sink
            pairs = [(sp.expr_const(lo), sp.expr_const(hi)) for lo, hi in intervals]
            return sp.expr_in_ranges(sp.expr_var(vid), pairs)
        return self._fold(_BIN_OR, [self._expr(d) for d in disjuncts])

    # -- cross-variable range disjunction (boolean selectors) -------------- #

    def _needs_selector_disjunction(self, disjuncts) -> bool:
        """True when a disjunction carries a bounded range that spans more than one
        variable (or an irreducible predicate) -- the case a native OR / single-var
        ``expr_in_ranges`` cannot express, requiring the selector encoding."""
        if not any(self._is_bounded_range(d) for d in disjuncts):
            return False                       # plain OR of comparisons: native fold
        vid = None
        for d in disjuncts:
            r = self._single_var_ranges(d)
            if r is None:
                return True                    # not a const-range predicate
            if vid is not None and r[0] != vid:
                return True                    # spans a second variable
            vid = r[0]
        return False                           # one variable: _or's expr_in_ranges

    def _add_selector_disjunction(self, disjuncts) -> None:
        """Encode ``D_0 || D_1 || ... || D_k`` over multiple variables with one
        boolean selector ``s_i in [0,1]`` per disjunct:

            (s_0>=1) || (s_1>=1) || ... || (s_k>=1)      -- at least one chosen
            s_i -> D_i         for each i                -- (s_i<=0) || <D_i clauses>

        Satisfiable iff some ``D_i`` holds, and every model satisfies at least one.
        Only OR-of-simple-comparisons clauses are emitted (dv-solve propagates those
        soundly -- verified). Selectors are auxiliary vars, never written back.
        """
        sp = self._sink
        sels = [self._new_selector_var() for _ in disjuncts]
        at_least_one = [sp.expr_binary(_BINOP[E.BinOp.GtE], sp.expr_var(s),
                                       sp.expr_const(1)) for s in sels]
        sp.add_constraint(self._fold(_BIN_OR, at_least_one))
        for s, d in zip(sels, disjuncts):
            not_s = sp.expr_binary(_BINOP[E.BinOp.LtE], sp.expr_var(s),
                                   sp.expr_const(0))          # !s_i  ==  (s_i <= 0)
            self._imply([not_s], [C.ConstraintExpr(expr=d)])

    def _new_selector_var(self) -> int:
        """Declare a fresh 1-bit [0,1] selector var and return its var_id."""
        vid = self._next_aux_vid
        self._next_aux_vid += 1
        self._sink.add_var(vid, 1, False, 0, 1)
        return vid

    def _is_bounded_range(self, d: E.Expr) -> bool:
        """True for disjunct forms that break a native OR (they carry a conjunction)."""
        if isinstance(d, E.ExprIn):
            return any(hi is not None for _, hi in self._ranges(d.container))
        if isinstance(d, E.ExprBin) and d.op is E.BinOp.And:
            return True
        if isinstance(d, E.ExprBool) and d.op is E.BoolOp.And:
            return True
        if isinstance(d, E.ExprCompare) and len(d.ops) >= 2:
            return True
        return False

    # -- single-variable interval analysis (for range disjunctions) -------- #

    def _single_var_ranges(self, e: E.Expr):
        """(var_id, [(lo, hi), ...]) if ``e`` is a single-var, const-bounded predicate.

        Handles comparisons, ``in`` ranges, ``&&``/``||`` and comparison chains over
        one variable (intersecting for AND, unioning for OR). Returns ``None`` when
        ``e`` spans another variable or uses a non-constant bound.
        """
        if isinstance(e, E.ExprBin):
            if e.op is E.BinOp.And:
                return self._combine([e.lhs, e.rhs], intersect=True)
            if e.op is E.BinOp.Or:
                return self._combine([e.lhs, e.rhs], intersect=False)
            if e.op in _CMP_BINOPS:
                return self._cmp_ranges(e.op, e.lhs, e.rhs)
            return None
        if isinstance(e, E.ExprBool):
            return self._combine(e.values, intersect=(e.op is E.BoolOp.And))
        if isinstance(e, E.ExprCompare):
            operands = [e.left] + list(e.comparators)
            parts = []
            for i, op in enumerate(e.ops):
                b = _CMP_TO_BIN.get(op)
                if b is None:
                    return None
                parts.append(self._cmp_ranges(b, operands[i], operands[i + 1]))
            return self._merge(parts, intersect=True)
        if isinstance(e, E.ExprIn):
            vid = self._field_vid(e.value)
            if vid is None:
                return None
            ivs = self._const_intervals(e.container)
            bounds = [b for r in self._ranges(e.container) for b in r if b is not None]
            if ivs is None or not self._by_value(vid, bounds):
                return None
            return self._clamp(vid, ivs)
        return None

    def _combine(self, exprs, intersect: bool):
        return self._merge([self._single_var_ranges(x) for x in exprs], intersect)

    def _merge(self, parts, intersect: bool):
        if any(p is None for p in parts):
            return None
        vid = parts[0][0]
        if any(p[0] != vid for p in parts):
            return None
        ivs = parts[0][1]
        for p in parts[1:]:
            ivs = _iv_intersect(ivs, p[1]) if intersect else ivs + p[1]
        return (vid, ivs)

    def _by_value(self, vid: int, consts) -> bool:
        """Does comparing var *vid* with the constants *consts* compare their
        values? The comparison's context is signed only when both sides are
        (Table 22), so a signed variable against an unsigned literal
        (``x < 0x10``), or an unsigned one against a negative constant, is
        compared as bit patterns. Interval folding reasons about values, so
        it applies only when the two agree; otherwise the solver, which
        applies the sizing rules, gets the comparison as written."""
        v = self._var_by_id[vid]
        for c in consts:
            _, signed = E.int_literal_type(c)
            if not ((v.signed and signed) or (not v.signed and int(c.value) >= 0)):
                return False
        return True

    def _cmp_ranges(self, op: E.BinOp, lhs: E.Expr, rhs: E.Expr):
        lv, lc = self._field_vid(lhs), _const_int(lhs)
        rv, rc = self._field_vid(rhs), _const_int(rhs)
        if lv is not None and rc is not None and self._by_value(lv, [rhs]):
            lo, hi = _var_domain(self._var_by_id[lv])
            return self._clamp(lv, _cmp_intervals(op, rc, lo, hi))
        if rv is not None and lc is not None and self._by_value(rv, [lhs]):
            lo, hi = _var_domain(self._var_by_id[rv])
            return self._clamp(rv, _cmp_intervals(_MIRROR[op], lc, lo, hi))
        return None

    def _clamp(self, vid: int, ivs):
        lo, hi = _var_domain(self._var_by_id[vid])
        return (vid, _iv_intersect(ivs, [(lo, hi)]))

    def _field_vid(self, e: E.Expr):
        if isinstance(e, E.ExprRefField):
            return self._slot_to_vid.get(e.index)
        return None

    def _const_intervals(self, container: E.Expr):
        out = []
        for lo, hi in self._ranges(container):
            lc = _const_int(lo)
            if lc is None:
                return None
            hc = lc if hi is None else _const_int(hi)
            if hc is None:
                return None
            out.append((lc, hc))
        return out

    # -- constraint-item dispatch (implies / if-else) ---------------------- #

    def add_constraint(self, con) -> None:
        """Lower one structured constraint item into the problem."""
        outer = self._con_loc
        self._con_loc = getattr(con, "loc", None) or outer
        try:
            self._add_constraint(con)
        except TranslateError as e:
            # a refusal deep in an expression is reported at its constraint
            if e.loc is None:
                e.loc = self._con_loc
            raise
        finally:
            self._con_loc = outer

    def _add_constraint(self, con) -> None:
        if isinstance(con, C.ConstraintExpr):
            self.add(con.expr)
            # LRM 13.4.2: a constraint on a list element that does not exist is
            # an error, not an element that reads 0. An unconditional `l[k]`
            # holds only while `l.size() > k`; the solve fails without it.
            sp = self._sink
            for aid, k in self._list_elems(con.expr, []):
                sp.add_constraint(sp.expr_binary(
                    _BIN_GT, sp.expr_array_size(aid), sp.expr_const(k)))
        elif isinstance(con, C.ConstraintImplies):
            self._imply(self._neg_literals(con.antecedent), con.body)
        elif isinstance(con, C.ConstraintIfElse):
            # if (cond) { then } else { else } == (cond -> then) && (!cond -> else).
            self._imply(self._neg_literals(con.cond), con.then_body)
            if con.else_body:
                # else antecedent is !cond, so its negation is cond -> the clause
                # prefix is the literals whose disjunction equals cond.
                self._imply(self._pos_literals(con.cond), con.else_body)
        elif isinstance(con, C.ConstraintForeach):
            self._add_foreach(con)
        elif isinstance(con, C.ConstraintUnique):
            self._add_unique(con)
        elif isinstance(con, C.ConstraintDist):
            self._add_dist(con)
        elif isinstance(con, C.ConstraintSoft):
            self._add_soft(con)
        elif isinstance(con, C.ConstraintSolveBefore):
            self._add_solve_before(con)
        else:
            raise TranslateError(
                "unsupported constraint form %s" % type(con).__name__)

    def _list_elems(self, e, out: list) -> list:
        """``(array id, k)`` of each list element ``l[k]`` (a constant k) that
        *e* reads unconditionally: not under ``||`` or ``?:``."""
        if isinstance(e, E.ExprSubscript) and not isinstance(e.slice, E.ExprSlice):
            aid = self._array_of(e.value)
            k = _eval_const_int(e.slice) if aid is not None else None
            if k is not None and (aid, k) not in out:
                out.append((aid, k))
            return out
        if _is_or(e) or isinstance(e, (E.ExprIfExp, _IfExpP2)):
            return out
        if isinstance(e, E.ExprBin):
            self._list_elems(e.lhs, out)
            self._list_elems(e.rhs, out)
        elif isinstance(e, E.ExprBool) and e.op is E.BoolOp.And:
            for v in e.values:
                self._list_elems(v, out)
        elif isinstance(e, E.ExprCompare):
            for v in [e.left] + list(e.comparators):
                self._list_elems(v, out)
        elif isinstance(e, E.ExprUnary):
            self._list_elems(e.operand, out)
        return out

    # dv-solve's AllDifferent propagator watches at most this many vars.
    _MAX_ALLDIFF = 16

    def _add_unique(self, con) -> None:
        """``unique { a, b, c };`` -- all listed members take distinct values.

        Preferred lowering is dv-solve's native ``add_all_different`` (global Hall-
        interval propagation), used when every item resolves to a distinct solver
        var and the set fits the propagator's watch limit. Otherwise -- more than
        16 items, a repeated var, or a non-variable item -- it falls back to
        **pairwise ``!=``** (``a!=b && a!=c && ...``), each ``x!=y`` emitted as the
        verified-sound ``(x<y) | (x>y)``. Both encodings are correct at every width
        (the historical width-32 ``add_all_different`` unsoundness -- it read tier-1
        bounds as raw int32 -- was fixed in ``_fire_all_different_32``).
        """
        items = list(con.items)
        if len(items) < 2:
            return                      # unique over 0 or 1 items is vacuously true
        vids = [self._item_vid(it) for it in items]
        if (all(v is not None for v in vids)
                and len(set(vids)) == len(vids)
                and len(vids) <= self._MAX_ALLDIFF):
            self._sink.add_all_different(vids)
            return
        # Fallback: pairwise inequality.
        for i in range(len(items)):
            for j in range(i + 1, len(items)):
                self._sink.add_constraint(
                    self._binary(E.BinOp.NotEq, items[i], items[j]))

    def _item_vid(self, e: E.Expr):
        """The solver var_id an item refers to (field or constant-index subscript),
        else ``None`` for anything that is not a plain variable reference."""
        if isinstance(e, E.ExprSubscript):
            if not self._is_rand_array(e.value) or isinstance(e.slice, E.ExprSlice):
                return None    # a bit or part select, or a list element
            e = self._resolve_subscript(e.value, e.slice)
        if isinstance(e, E.ExprRefField):
            return self._slot_to_vid.get(e.index)
        return None

    def _add_foreach(self, con) -> None:
        """Iterative constraint ``foreach (arr[i]) { body }`` -- unrolled per element.

        A rand array is flattened into one solver var per element (recorded in the
        problem's ``arrays`` map: array base slot -> ordered element slots). For each
        index ``i`` in ``[0, size)`` the body is rewritten with ``i`` substituted for
        the index variable and every ``arr[<const>]`` resolved to that element's own
        ``ExprRefField``, then lowered through the normal constraint machinery. This
        mirrors the compile-time (`sw_solve`) and Python-runtime unrolling.
        """
        if not isinstance(con.array, E.ExprRefField):
            raise TranslateError("foreach array must be a field reference")
        aid = self._array_of(con.array)
        if aid is not None:
            self._add_array_foreach(aid, con)
            return
        elems = self._arrays.get(con.array.index)
        if elems is None:
            raise TranslateError(
                "foreach iterates slot %d, which is not a declared rand array"
                % con.array.index)
        if not con.index_var:
            raise TranslateError("foreach constraint has no index variable")
        for i in range(len(elems)):
            for item in con.body:
                self.add_constraint(self._foreach_rewrite(item, con.index_var, i))

    def _add_array_foreach(self, aid: int, con) -> None:
        """``foreach (l[i]) { body }`` over a list: the solver's own foreach,
        the body held once per element of the list's length at solve time;
        ``i`` reads the loop index and ``l[i]`` the element."""
        if not con.index_var:
            raise TranslateError("foreach constraint has no index variable")
        level = self._level
        self._level += 1
        self._loop_vars[con.index_var] = level
        self._sink.foreach_begin(aid, level)
        try:
            for item in con.body:
                self.add_constraint(item)
        finally:
            self._sink.foreach_end()
            del self._loop_vars[con.index_var]
            self._level -= 1

    def _foreach_rewrite(self, node, idx_name: str, idx_val: int):
        """Copy a constraint/expr subtree, resolving one foreach iteration.

        Replaces the loop variable (``ExprRefLocal(idx_name)``) with the concrete
        integer ``idx_val`` and resolves any ``array[<const>]`` subscript to the
        element's ``ExprRefField``. Recurses structurally over dataclass nodes so it
        reaches nested constraint bodies (implies/if/inner foreach) too.
        """
        if isinstance(node, E.ExprRefLocal) and node.name == idx_name:
            return E.ExprConstant(value=idx_val)
        if isinstance(node, E.ExprSubscript):
            value = self._foreach_rewrite(node.value, idx_name, idx_val)
            sl = self._foreach_rewrite(node.slice, idx_name, idx_val)
            if self._is_rand_array(value) and not isinstance(sl, E.ExprSlice):
                return self._resolve_subscript(value, sl)
            # A bit or part select of an element (`arr[i][3:0]`), or a list's
            # element: left for _expr, which tells them apart by type.
            return _dc.replace(node, value=value, slice=sl)
        if _dc.is_dataclass(node) and not isinstance(node, type):
            repl = {}
            for f in _dc.fields(node):
                val = getattr(node, f.name)
                if isinstance(val, (E.Expr, C.Constraint)):
                    repl[f.name] = self._foreach_rewrite(val, idx_name, idx_val)
                elif isinstance(val, list) and any(
                        isinstance(x, (E.Expr, C.Constraint)) for x in val):
                    repl[f.name] = [
                        self._foreach_rewrite(x, idx_name, idx_val)
                        if isinstance(x, (E.Expr, C.Constraint)) else x
                        for x in val]
            new_node = _dc.replace(node, **repl) if repl else node
            # Fold a now-constant arithmetic subtree (e.g. `i * 10` once `i` is
            # substituted) so the solver sees a literal rather than const-op-const,
            # which its compiler does not reduce.
            if isinstance(new_node, E.Expr):
                folded = _eval_const_int(new_node)
                if folded is not None:
                    return E.ExprConstant(value=folded)
            return new_node
        return node

    def _resolve_subscript(self, value: E.Expr, slice_expr: E.Expr) -> E.Expr:
        """``arr[<const>]`` -> the element's ``ExprRefField`` (via the arrays map)."""
        if not isinstance(value, E.ExprRefField):
            raise TranslateError(
                "array subscript base must be a rand array field reference")
        elems = self._arrays.get(value.index)
        if elems is None:
            raise TranslateError(
                "subscript over slot %d, which is not a declared rand array"
                % value.index)
        k = _eval_const_int(slice_expr)
        if k is None:
            raise TranslateError(
                "array subscript index must be constant after foreach unrolling")
        if k < 0 or k >= len(elems):
            raise TranslateError(
                "array index %d out of range [0, %d)" % (k, len(elems)))
        return E.ExprRefField(base=value.base, index=elems[k])

    def _add_solve_before(self, con) -> None:
        """``solve <before> before <after>;`` -- a solver *ordering* hint.

        Per PSS, ``solve...before`` affects only the probability distribution of the
        chosen solution, never the set of legal solutions. dv-solve exposes no
        variable-ordering / decision-priority input (neither in the problem blob nor
        in ``SolveOpts`` -- decision order is an internal MRV/fair-pick heuristic), so
        the hint cannot be honoured and is dropped. This is sound: every hard
        constraint is still enforced, and because the oracle and the native engine
        solve the identical blob they remain in lock-step. We accept it (rather than
        reject) so scenarios that use ``solve...before`` lower and run. The lifted
        form (``ScSolveProblem.solve_before``) is likewise ignored by
        :func:`translate`.
        """
        return

    def _add_soft(self, con) -> None:
        """Soft (relaxable) constraint: ``soft expr;``.

        Lowered to dv-solve's ``add_soft_constraint``, which gates the constraint
        behind a pinned assumption var and relaxes it (drops the whole soft) when it
        conflicts with the hard constraint system or a higher-ranked soft -- never
        violating a hard one. A
        soft is *honoured* when satisfiable for simple ``field <op> const`` forms;
        richer bodies (ranges, disjunctions) are safely dropped on conflict but may
        be ignored when satisfiable (a missed bias, never an unsound result). Both
        the oracle and the native engine solve the identical lowered blob, so the
        relaxation decision is deterministic and identical on both sides.
        """
        priority = self._soft_priority.get(id(con))
        if priority is None:
            raise TranslateError(
                "a soft constraint under a condition or foreach is not supported")
        self._sink.add_soft_constraint(self._expr(con.expr), priority)

    def _add_dist(self, con) -> None:
        """Weighted value distribution: ``target dist { rng := w, ... }``."""
        vid = self._field_vid(con.target)
        if vid is None:
            raise TranslateError("dist target must be a declared rand field")
        entries = []
        for dw in con.weights:
            lo, hi = self._dist_range(dw.rng)
            w = 1 if dw.weight is None else _const_int(dw.weight)
            if w is None:
                raise TranslateError("dist weight must be a constant")
            # DistWeight.per_value is True for `:/` (weight split across the range);
            # the native DistEntry.is_per_value is 1 for `:=` (weight on each value),
            # so it is the inverse. No operator written (weight 1) is `:=`.
            entries.append({"lo": lo, "hi": hi, "weight": w,
                            "is_per_value": not dw.per_value})
        if not entries:
            raise TranslateError("dist constraint has no weighted entries")
        self._sink.add_dist(vid, entries)

    def _dist_range(self, rng: E.Expr):
        if isinstance(rng, E.ExprRange):
            lo = _const_int(rng.lower)
            hi = lo if rng.upper is None else _const_int(rng.upper)
        elif isinstance(rng, E.ExprConstant):
            lo = hi = _const_int(rng)
        else:
            lo = hi = None
        if lo is None or hi is None:
            raise TranslateError("dist range bounds must be constants")
        return lo, hi

    def _imply(self, neg_lits, body) -> None:
        """Emit clauses for ``A -> body`` where ``neg_lits`` are the literals of !A.

        Each clause is ``(!A) OR consequent_literal``, which the solver enforces as
        an OR of simple comparisons (expr_ite is unreliable here). A range in the
        consequent (a conjunction ``x>=lo && x<=hi``) splits into two such clauses.
        """
        for item in body:
            if not isinstance(item, C.ConstraintExpr):
                raise TranslateError(
                    "implication/if body must be plain boolean constraints (got %s)"
                    % type(item).__name__)
            for clause in self._consequent_clauses(item.expr):
                self._sink.add_constraint(self._fold(_BIN_OR, neg_lits + clause))

    def _neg_comparison(self, op: E.BinOp, lhs: E.Expr, rhs: E.Expr):
        """Literals whose disjunction equals ``!(lhs op rhs)``."""
        sp = self._sink
        l, r = self._expr(lhs), self._expr(rhs)
        if op is E.BinOp.Eq:
            return [sp.expr_binary(_BIN_LT, l, r), sp.expr_binary(_BIN_GT, l, r)]
        if op is E.BinOp.NotEq:
            return [sp.expr_binary(_BINOP[E.BinOp.Eq], l, r)]
        neg = {E.BinOp.Lt: E.BinOp.GtE, E.BinOp.LtE: E.BinOp.Gt,
               E.BinOp.Gt: E.BinOp.LtE, E.BinOp.GtE: E.BinOp.Lt}[op]
        return [sp.expr_binary(_BINOP[neg], l, r)]

    def _neg_literals(self, a: E.Expr):
        """Literals whose disjunction equals ``!a`` (a = a conjunction of atoms)."""
        if isinstance(a, E.ExprBin):
            if a.op is E.BinOp.And:
                return self._neg_literals(a.lhs) + self._neg_literals(a.rhs)
            if a.op in _CMP_BINOPS:
                return self._neg_comparison(a.op, a.lhs, a.rhs)
        if isinstance(a, E.ExprBool) and a.op is E.BoolOp.And:
            out = []
            for v in a.values:
                out += self._neg_literals(v)
            return out
        if isinstance(a, E.ExprCompare):
            out = []
            operands = [a.left] + list(a.comparators)
            for i, op in enumerate(a.ops):
                b = _CMP_TO_BIN.get(op)
                if b is None:
                    raise TranslateError("unsupported comparison op %s" % op.name)
                out += self._neg_comparison(b, operands[i], operands[i + 1])
            return out
        if isinstance(a, E.ExprUnary) and a.op is E.UnaryOp.Not:
            return self._one_clause(a.operand)          # !!e is e
        if _is_value(a):
            # A bare boolean holds when nonzero: its negation is `a == 0`.
            return self._neg_comparison(E.BinOp.NotEq, a, _ZERO)
        if isinstance(a, E.ExprIn):
            rngs = self._ranges(a.container)
            if len(rngs) != 1 or rngs[0][1] is None:
                raise TranslateError("antecedent 'in' must be a single range")
            lo, hi = rngs[0]
            x = self._expr(a.value)
            return [self._sink.expr_binary(_BIN_LT, x, self._expr(lo)),
                    self._sink.expr_binary(_BIN_GT, x, self._expr(hi))]
        raise TranslateError(
            "unsupported antecedent %s (want a conjunction of comparisons/ranges)"
            % type(a).__name__)

    def _pos_literals(self, a: E.Expr):
        """Literals whose disjunction equals ``a`` (a = a disjunction of comparisons)."""
        if isinstance(a, E.ExprBin):
            if a.op is E.BinOp.Or:
                return self._pos_literals(a.lhs) + self._pos_literals(a.rhs)
            if a.op in _CMP_BINOPS:
                return self._one_clause(a)
        if isinstance(a, E.ExprBool) and a.op is E.BoolOp.Or:
            out = []
            for v in a.values:
                out += self._pos_literals(v)
            return out
        if isinstance(a, E.ExprCompare) and len(a.ops) == 1:
            return self._one_clause(a)
        if (isinstance(a, E.ExprUnary) and a.op is E.UnaryOp.Not) or _is_value(a):
            return self._one_clause(a)
        raise TranslateError(
            "if/else condition %s is unsupported with a non-empty else (want a "
            "comparison or a disjunction of comparisons)" % type(a).__name__)

    def _consequent_clauses(self, e: E.Expr):
        """A conjunction of clauses (each a list of literals) for a consequent expr."""
        if isinstance(e, E.ExprBin) and e.op is E.BinOp.And:
            return self._consequent_clauses(e.lhs) + self._consequent_clauses(e.rhs)
        if isinstance(e, E.ExprBool) and e.op is E.BoolOp.And:
            out = []
            for v in e.values:
                out += self._consequent_clauses(v)
            return out
        disj = self._disjuncts(e)
        if len(disj) > 1:
            # `x in [0, 1] || y == 0` (LRM Ex 170): distribute the OR over each
            # disjunct's clauses, (x>=0 || y==0) && (x<=1 || y==0), so every
            # clause stays a flat OR of comparisons.
            out = [[]]
            for d in disj:
                out = [c + lits for c in out for lits in self._consequent_clauses(d)]
                if len(out) > _MAX_CNF_CLAUSES:
                    raise TranslateError(
                        "a disjunction of conjunctions expands to more than %d "
                        "clauses" % _MAX_CNF_CLAUSES)
            return out
        if isinstance(e, E.ExprIn):
            rngs = self._ranges(e.container)
            x = self._expr(e.value)
            if len(rngs) == 1:
                lo, hi = rngs[0]
                if hi is None:
                    return [[self._sink.expr_binary(_BINOP[E.BinOp.Eq], x, self._expr(lo))]]
                return [[self._sink.expr_binary(_BINOP[E.BinOp.GtE], x, self._expr(lo))],
                        [self._sink.expr_binary(_BINOP[E.BinOp.LtE], x, self._expr(hi))]]
            # A pure discrete union `x in {a, b, c}` is one OR-of-equalities clause.
            if all(hi is None for _, hi in rngs):
                return [[self._sink.expr_binary(_BINOP[E.BinOp.Eq], x, self._expr(lo))
                         for lo, _ in rngs]]
            raise TranslateError(
                "consequent 'in' with a union of ranges is unsupported (a disjunction "
                "of conjunctions has no CNF-clause form here)")
        if isinstance(e, E.ExprCompare):
            operands = [e.left] + list(e.comparators)
            out = []
            for i, op in enumerate(e.ops):
                b = _CMP_TO_BIN.get(op)
                if b is None:
                    raise TranslateError("unsupported comparison op %s" % op.name)
                out.append(self._one_clause(E.ExprBin(lhs=operands[i], op=b,
                                                      rhs=operands[i + 1])))
            return out
        # A single clause (a comparison or a disjunction of comparisons).
        return [self._one_clause(e)]

    def _one_clause(self, e: E.Expr):
        """Literals of a single clause: a comparison or a disjunction of comparisons."""
        if isinstance(e, E.ExprBin):
            if e.op is E.BinOp.Or:
                return self._one_clause(e.lhs) + self._one_clause(e.rhs)
            if e.op is E.BinOp.NotEq:
                # Two literals, not one BIN_NEQ -- and NOT the old "BIN_NEQ is
                # buggy" workaround, which is gone. A clause here is a list that
                # the caller OR-folds with the antecedent's literals, and
                # splitting `!=` into its two halves at that level is what lets
                # the whole clause stay a flat disjunction of simple
                # comparisons, which is the form `_imply` documents dv-solve
                # propagates soundly.
                l, r = self._expr(e.lhs), self._expr(e.rhs)
                return [self._sink.expr_binary(_BIN_LT, l, r),
                        self._sink.expr_binary(_BIN_GT, l, r)]
            if e.op in _CMP_BINOPS:
                return [self._sink.expr_binary(_BINOP[e.op], self._expr(e.lhs),
                                             self._expr(e.rhs))]
        if isinstance(e, E.ExprBool) and e.op is E.BoolOp.Or:
            out = []
            for v in e.values:
                out += self._one_clause(v)
            return out
        if isinstance(e, E.ExprUnary) and e.op is E.UnaryOp.Not:
            return self._neg_literals(e.operand)
        if _is_value(e):
            return self._neg_comparison(E.BinOp.Eq, e, _ZERO)   # e != 0
        raise TranslateError(
            "cannot place %s in a disjunctive clause (want comparisons)"
            % type(e).__name__)


def translate(problem: SC.ScSolveProblem, sink) -> Dict[int, int]:
    """Translate *problem* into *sink*; return its write-back map.

    The map takes an object field slot to the solver var_id holding its value
    (equal in the rand-only layout, distinct when non-rand fields are
    interleaved). Raises :class:`TranslateError` on a constraint the solver
    cannot take, with nothing dropped.

    ``problem.solve_before`` (the lifted ``solve...before`` ordering pairs) is
    intentionally ignored: it is a distribution-only hint and dv-solve exposes no
    ordering input, so it cannot affect the solution set (see ``_add_solve_before``).
    """
    tr = ProblemTranslator(problem, sink)
    for con in problem.constraints:
        tr.add_constraint(con)
    return writeback_slots(problem)


def writeback_slots(problem: SC.ScSolveProblem) -> Dict[int, int]:
    """The way back from a solution: object field slot -> solver var_id."""
    return {slot_of(v): v.var_id for v in problem.vars
            if not getattr(v, "input", False)}
