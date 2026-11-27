"""Bit and part selects of an integer in a constraint (LRM 8.6.1).

`x[3]` and `x[31:28]` reach the walk as an ``ExprSubscript``, the node an
array index uses too; a subscript of a rand integer var is a select of its
bits, lowered to dv-solve's EXPR_EXTRACT (a run-time bit index to a shift
truncated to one bit). It used to be resolved as an array element and refused
("subscript over slot N, which is not a declared rand array").
"""

import ctypes

import pytest

pytest.importorskip("dv_solve.problem")

from zuspec.ir.core import constraint as C
from zuspec.ir.core import expr as E
from zuspec.ir.core import scenario as SC
from zuspec.solver.translate import TranslateError, build_solve_blob

from dv_solve.ctx import SOLVE_OK, SolveCtx


def V(i, width=32, signed=False):
    return SC.ScSolveVar(name="f%d" % i, var_id=i, width=width, signed=signed)


def F(i):
    return E.ExprRefField(base=E.TypeExprRefSelf(), index=i)


def K(n, width=None, signed=None):
    return E.ExprConstant(value=n, width=width, signed=signed)


def EQ(l, r):
    return C.ConstraintExpr(expr=E.ExprBin(lhs=l, op=E.BinOp.Eq, rhs=r))


def PART(x, hi, lo):
    return E.ExprSubscript(value=x, slice=E.ExprSlice(upper=K(hi), lower=K(lo),
                                                      is_bit_slice=True))


def BIT(x, i):
    return E.ExprSubscript(value=x, slice=i if isinstance(i, E.Expr) else K(i))


def _solve(vars_, cons, seed):
    p = SC.ScSolveProblem(vars=list(vars_), constraints=list(cons),
                          writeback={v.name: v.var_id for v in vars_})
    blob, _ = build_solve_blob(p)
    raw = (ctypes.c_uint8 * len(blob)).from_buffer_copy(blob)
    ctx = SolveCtx(raw)
    try:
        assert ctx.solve(seed=seed) == SOLVE_OK
        return {v.var_id: ctx.get_value(v.var_id) for v in vars_}
    finally:
        ctx.destroy()


@pytest.mark.parametrize("seed", range(8))
def test_part_and_bit_selects(seed):
    got = _solve([V(0), V(1, width=16)],
                 [EQ(PART(F(0), 1, 0), K(0)),
                  EQ(PART(F(0), 31, 28), K(0xA, width=4, signed=False)),
                  EQ(BIT(F(1), 0), K(0)),
                  EQ(BIT(F(1), 15), K(1))], seed)
    assert got[0] & 3 == 0 and got[0] >> 28 == 0xA
    assert got[1] & 1 == 0 and got[1] >> 15 == 1


def test_run_time_bit_index():
    got = _solve([V(0, width=16), V(1, width=4)],
                 [EQ(BIT(F(0), F(1)), K(1)), EQ(F(0), K(0x0100))], 3)
    assert got == {0: 0x100, 1: 8}


@pytest.mark.parametrize("sel,match", [
    (lambda: E.ExprSubscript(value=F(0), slice=E.ExprSlice(
        upper=F(1), lower=K(0), is_bit_slice=True)), "must be constant"),
    (lambda: PART(F(0), 16, 0), r"\[16:0\] is outside a 16-bit"),
    (lambda: BIT(F(0), 16), r"\[16\] is outside a 16-bit"),
])
def test_refusals_are_located(sel, match):
    loc = object()
    con = EQ(sel(), K(1))
    con.loc = loc
    p = SC.ScSolveProblem(vars=[V(0, width=16), V(1, width=4)], constraints=[con],
                          writeback={"f0": 0, "f1": 1})
    with pytest.raises(TranslateError, match=match) as ei:
        build_solve_blob(p)
    assert ei.value.loc is loc
