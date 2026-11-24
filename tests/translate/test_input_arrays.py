"""A list a constraint reads is an input array of the solve (F6.10d):
``x in l`` is an OR over its elements, ``l.size()`` its length, and both take
the list's contents when solved (dv-solve's handle, sizes per call)."""
import pytest

from zuspec.ir.core import expr as E
from zuspec.ir.core import constraint as C
from zuspec.ir.core import scenario as SC

from zuspec.solver.translate import TranslateError, build_solve_blob

handle = pytest.importorskip("dv_solve.handle")


def _ref(slot):
    return E.ExprRefField(base=E.TypeExprRefSelf(), index=slot)


def _size(slot):
    return E.ExprCall(func=E.ExprAttribute(value=_ref(slot), attr="size"), args=[])


def _cmp(op, a, b):
    return E.ExprCompare(left=a, ops=[op], comparators=[b])


def _problem(*cons, inputs=0):
    """x (slot 0, rand), *inputs* input scalars (slots 1..), list l (slot 9)."""
    vs = [SC.ScSolveVar(name="x", var_id=0, slot=0, width=32, signed=True)]
    vs += [SC.ScSolveVar(name="m%d" % i, var_id=i + 1, slot=i + 1, width=32,
                         signed=True, input=True) for i in range(inputs)]
    arr = SC.ScSolveArray(name="l", array_id=0, slot=9, width=32, signed=True)
    return SC.ScSolveProblem(vars=vs, input_arrays=[arr],
                             constraints=[C.ConstraintExpr(expr=c) for c in cons])


def _solve(problem, elems, seed, state=None):
    blob, _ = build_solve_blob(problem)
    h = handle.SolveHandle(blob, vars=[(v.width, v.signed) for v in problem.vars],
                           arrays=[(a.width, a.signed) for a in problem.input_arrays])
    rc, values, _ = h.randomize(seed=seed, state=state or {}, arrays=[elems])
    return rc, values


def test_in_list_takes_the_lists_contents():
    p = _problem(E.ExprIn(value=_ref(0), container=_ref(9)))
    seen = set()
    for seed in range(1, 40):
        rc, vals = _solve(p, [3, 5, 7], seed)
        assert rc == handle.RANDOMIZE_OK
        seen.add(vals[0])
    assert seen == {3, 5, 7}
    rc, vals = _solve(p, [-4], 1)
    assert rc == handle.RANDOMIZE_OK and vals[0] == -4


def test_in_an_empty_list_is_unsat():
    p = _problem(E.ExprIn(value=_ref(0), container=_ref(9)))
    assert _solve(p, [], 1)[0] == handle.RANDOMIZE_UNSAT


def test_size_is_the_lists_length_with_inputs_as_state():
    # x == l.size() + m  (m an input scalar, pinned as state)
    p = _problem(_cmp(E.CmpOp.Eq, _ref(0),
                      E.ExprBin(lhs=_size(9), op=E.BinOp.Add, rhs=_ref(1))), inputs=1)
    rc, vals = _solve(p, [1, 2, 3, 4], 1, state={1: 10})
    assert rc == handle.RANDOMIZE_OK and vals[0] == 14


def test_a_list_read_otherwise_is_refused():
    p = _problem(_cmp(E.CmpOp.Eq, _ref(0), _ref(9)))
    with pytest.raises(TranslateError, match="other than by `in` or size"):
        build_solve_blob(p)
