"""Check a proposed partition and evaluate its generating function; no Normaliz needed.

Run python verify_pieces.py with islpy 2026.2.2 and SymPy 1.14.
"""
import itertools
import json
from pathlib import Path
import islpy as isl
import sympy as sy

C = isl.DEFAULT_CONTEXT
coords = "[a,b,c,d,e,f]"
mat = (("0", "a", "b", "c"),
       ("a", "b+c-d-e", "d", "e"),
       ("b", "d", "a+c-d-f", "f"),
       ("c", "e", "f", "a+b-e-f"))


def image_map(entries):
    targets = ",".join(entries)
    return isl.Map.read_from_str(C, "{ " + coords + " -> [" + targets + "] }")


def lex_minima():
    original = image_map(itertools.chain.from_iterable(mat))
    feasible = isl.Set.read_from_str(C, "{ " + coords + " : " +
            " and ".join(f"{entry} >= 0" for row in mat for entry in row) + " }")
    # The pullback of the strict lex relation compares the two images at
    # the same source tuple. Intersecting with the identity enforces this.
    ident = isl.Map.identity(feasible.get_space().map_from_set())
    strict = isl.Map.lex_lt(original.get_space().range())
    smaller_than_original = strict.apply_range(original.reverse())
    for rows in itertools.permutations(range(4)):
        for cols in itertools.permutations(range(4)):
            perm = image_map(mat[i][j] for i in rows for j in cols)
            bad = perm.apply_range(smaller_than_original).intersect(ident).domain()
            feasible = feasible.subtract(bad).coalesce()
    return feasible


def generated(offset, rays):
    assert len(offset) == 6 and all(len(v) == 6 for v in rays)
    assert sy.Matrix(rays).rank() == len(rays)
    var = [f"t{i}" for i in range(len(rays))]
    equations = []
    for j, x in enumerate("abcdef"):
        expr = " + ".join([str(offset[j])] + [f"({v[j]})*{t}" for t, v in zip(var, rays)])
        # ISL's integer coefficient syntax accepts signed literal coefficients directly.
        expr = expr.replace("(", "").replace(")", "")
        equations.append(f"{x} = {expr}")
    cond = " and ".join(equations + [f"{t} >= 0" for t in var])
    return isl.Set.read_from_str(C, "{ " + coords + " : exists " + ",".join(var) + " : " + cond + " }")


def main():
    pieces = json.loads(Path(__file__).with_name("pieces.json").read_text())
    actual = lex_minima()
    union = isl.Set.empty(actual.get_space())
    x = sy.Symbol("x")
    F = 0
    for offset, rays in pieces:
        cell = generated(offset, rays)
        assert union.is_disjoint(cell)
        union = union.union(cell)
        degrees = [sum(v[:3]) for v in rays]
        degree = sum(offset[:3])
        assert degree >= 0 and all(d > 0 for d in degrees)
        F = sy.cancel(F + x**degree / sy.prod(1 - x**d for d in degrees))
    assert union.is_equal(actual)
    nums = [1, 0, 2, 1, 8, 9, 23, 23, 43, 42, 60, 59, 70, 65, 76, 59, 64,
            48, 45, 28, 33, 15, 17, 9, 6, 3, 1]
    Q = sy.prod(1 - x**d for d in (1, 3, 3, 4, 4, 6, 9))
    P = sum(c * x**j for j,c in enumerate(nums))
    assert sy.cancel(Q * F - (1-x**4)*P) == 0
    print(f"Verified {len(pieces)} disjoint, injectively parametrized pieces; rational identity exact.")


if __name__ == "__main__":
    main()
