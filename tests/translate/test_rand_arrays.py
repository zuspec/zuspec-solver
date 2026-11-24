"""A `rand list` is a solved array of the problem (F6.10e): its length is
the list's own when solved, its elements are picked under `foreach (l[i])`
constraints, and `l[i]` reads an element at any index."""
import pytest

from zuspec.ir.core import expr as E
from zuspec.ir.core import constraint as C
from zuspec.ir.core import scenario as SC

from zuspec.solver.translate import TranslateError, build_solve_blob

handle = pytest.importorskip("dv_solve.handle")


def _ref(slot):
    return E.ExprRefField(base=E.TypeExprRefSelf(), index=slot)


def _elem(slot, idx):
    return E.ExprSubscript(value=_ref(slot), slice=idx)


def _i():
    return E.ExprRefLocal(name="i")


def _cmp(op, a, b):
    return E.ExprCompare(left=a, ops=[op], comparators=[b])


def _k(v):
    return E.ExprConstant(value=v)


def _problem(*cons, width=8, signed=False):
    """x (slot 0, rand int), rand list l (slot 9) of bit[width]."""
    vs = [SC.ScSolveVar(name="x", var_id=0, slot=0, width=32, signed=True)]
    arr = SC.ScSolveArray(name="l", array_id=0, slot=9, width=width,
                          signed=signed, rand=True)
    return SC.ScSolveProblem(vars=vs, input_arrays=[arr], constraints=list(cons))


def _foreach(*body):
    return C.ConstraintForeach(array=_ref(9), index_var="i",
                               body=[C.ConstraintExpr(expr=b) for b in body])


def _solve(problem, n, seed):
    blob, _ = build_solve_blob(problem)
    h = handle.SolveHandle(blob, vars=[(v.width, v.signed) for v in problem.vars],
                           arrays=[(a.width, a.signed) for a in problem.input_arrays])
    rc, values, elems = h.randomize(seed=seed, arrays=[[0] * n])
    return rc, values, elems[0]


def test_foreach_bounds_every_element_of_the_lists_length():
    p = _problem(_foreach(_cmp(E.CmpOp.Lt, _elem(9, _i()), _k(10)),
                          _cmp(E.CmpOp.Gt, _elem(9, _i()), _k(2))))
    seen = set()
    for seed in range(1, 20):
        rc, _, elems = _solve(p, 5, seed)
        assert rc == handle.RANDOMIZE_OK and len(elems) == 5
        assert all(2 < e < 10 for e in elems)
        seen.update(elems)
    assert len(seen) > 3
    rc, _, elems = _solve(p, 0, 1)
    assert rc == handle.RANDOMIZE_OK and elems == []


def test_foreach_index_orders_the_elements():
    # foreach (l[i]) l[i] == i * 2
    p = _problem(_foreach(_cmp(E.CmpOp.Eq, _elem(9, _i()),
                               E.ExprBin(lhs=_i(), op=E.BinOp.Mult, rhs=_k(2)))))
    rc, _, elems = _solve(p, 4, 3)
    assert rc == handle.RANDOMIZE_OK and elems == [0, 2, 4, 6]


def test_scalar_reads_a_fixed_element_and_in_reads_solved_ones():
    # foreach (l[i]) l[i] < 4;  x == l[1] + 100;  then x - 100 in l
    p = _problem(_foreach(_cmp(E.CmpOp.Lt, _elem(9, _i()), _k(4))),
                 C.ConstraintExpr(expr=_cmp(E.CmpOp.Eq, _ref(0),
                                            E.ExprBin(lhs=_elem(9, _k(1)),
                                                      op=E.BinOp.Add, rhs=_k(100)))))
    for seed in range(1, 10):
        rc, vals, elems = _solve(p, 3, seed)
        assert rc == handle.RANDOMIZE_OK
        assert vals[0] == elems[1] + 100 and all(e < 4 for e in elems)


def test_contradictory_foreach_is_unsat_only_when_the_list_has_elements():
    p = _problem(_foreach(_cmp(E.CmpOp.Gt, _elem(9, _i()), _k(300))))
    assert _solve(p, 2, 1)[0] == handle.RANDOMIZE_UNSAT
    assert _solve(p, 0, 1)[0] == handle.RANDOMIZE_OK


def test_range_disjunction_in_a_list_foreach_is_refused():
    # foreach (l[i]) (l[i] >= 1 && l[i] <= 3) || x == 7: one selector var
    # cannot choose per element.
    body = E.ExprBool(op=E.BoolOp.Or, values=[
        E.ExprBool(op=E.BoolOp.And, values=[
            _cmp(E.CmpOp.GtE, _elem(9, _i()), _k(1)),
            _cmp(E.CmpOp.LtE, _elem(9, _i()), _k(3))]),
        _cmp(E.CmpOp.Eq, _ref(0), _k(7))])
    with pytest.raises(TranslateError, match="inside a foreach over a list"):
        build_solve_blob(_problem(_foreach(body)))
