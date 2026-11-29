"""Verify Jovovic's A052281 generating function by exact integer polyhedra.

Python 3.13, islpy 2026.2.2, PyNormaliz 2.24, SymPy 1.14.
Run: python verify.py
"""
from functools import cache
from itertools import permutations

import islpy as isl
import sympy
from PyNormaliz import Cone

DIM = 6
context = isl.DEFAULT_CONTEXT
space = isl.Space.create_from_names(context, set=list("abcdef"))
local_space = isl.LocalSpace.from_space(space)
zero = (0,) * DIM
units = [tuple(int(i == j) for j in range(DIM)) for i in range(DIM)]


def minus(x, y):
    return tuple(u - v for u, v in zip(x, y))


def plus(x, y):
    return tuple(u + v for u, v in zip(x, y))


a, b, c, d, e, f = units
matrix = ((zero, a, b, c),
          (a, minus(plus(b, c), plus(d, e)), d, e),
          (b, d, minus(plus(a, c), plus(d, f)), f),
          (c, e, f, minus(plus(a, b), plus(e, f))))
original = sum(matrix, ())


@cache
def constraint(vector, relation, threshold=0):
    if relation == "=":
        row = isl.Constraint.equality_alloc(local_space)
    else:
        assert relation == ">="
        row = isl.Constraint.inequality_alloc(local_space)
    row = row.set_constant_val(-threshold)
    for i, v in enumerate(vector):
        row = row.set_coefficient_val(isl.dim_type.set, i, v)
    return row


def chambers():
    # The first row of a lex minimum must be nondecreasing.
    base = isl.BasicSet.universe(space)
    for v in sorted(set(original) | {minus(b, a), minus(c, b)}):
        base = base.add_constraint(constraint(v, ">="))

    feasible = isl.Set.from_basic_set(base)
    differences = set()
    for rows in permutations(range(4)):
        for columns in permutations(range(4)):
            image = (matrix[i][j] for i in rows for j in columns)
            test = tuple(minus(v, w) for v, w in zip(image, original))
            # A previously tested difference is zero if this position is reached.
            test = tuple(dict.fromkeys(v for v in test if v != zero))
            if test:
                differences.add(test)

    for test in sorted(differences, key=lambda t: (len(t), t)):
        equal_prefix = base
        bad = isl.Set.empty(space)
        for v in test:
            neg_v = minus(zero, v)
            bad = bad.union(equal_prefix.add_constraint(constraint(neg_v, ">=", 1)))
            equal_prefix = equal_prefix.add_constraint(constraint(v, "="))
            if equal_prefix.is_empty():
                break
        feasible = feasible.subtract(bad).coalesce()
    return feasible.make_disjoint().get_basic_sets()


x = sympy.Symbol("x")


def numerator(coefficients):
    return sum(c * x**i for i, c in enumerate(coefficients))


def denominator(degrees):
    return sympy.prod(1 - x**d for d in degrees)


def series(cell):
    assert cell.dim(isl.dim_type.div) == 0
    constraints = {"inhom_inequalities": [], "inhom_equations": []}
    for row in cell.get_constraints():
        coefficients = [row.get_coefficient_val(isl.dim_type.set, i).to_python()
                        for i in range(DIM)]
        coefficients.append(row.get_constant_val().to_python())
        kind = "inhom_equations" if row.is_equality() else "inhom_inequalities"
        constraints[kind].append(coefficients)
    cone = Cone(**{kind: rows for kind, rows in constraints.items() if rows},
                grading=[[1, 1, 1, 0, 0, 0]])
    cone.Compute("HilbertSeries", "NoGradingDenom")
    coefficients, degrees, shift = cone.HilbertSeries()
    return x**shift * numerator(coefficients) / denominator(degrees)


def main():
    cells = chambers()
    reduced = 0
    for cell in cells:
        reduced = sympy.cancel(reduced + series(cell))
    full = reduced / (1 - x**4)
    claimed = numerator([1, 0, 2, 1, 8, 9, 23, 23, 43, 42, 60, 59, 70, 65,
                         76, 59, 64, 48, 45, 28, 33, 15, 17, 9, 6, 3, 1])
    claimed /= denominator([1, 3, 3, 4, 4, 6, 9])
    assert sympy.cancel(full - claimed) == 0
    print(f"{len(cells)} disjoint cells; generating functions equal")


if __name__ == "__main__":
    main()
