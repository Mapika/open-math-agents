"""Classify unpadded decimal Kaprekar cycles of period three in all widths.

Requires Python >= 3.10 and islpy. Run python verify.py --jobs 4.
The infeasibility and equality tests are *integer* polyhedron operations.
"""
import argparse
from concurrent.futures import ProcessPoolExecutor
from functools import lru_cache

import islpy as isl

SPACE = isl.Space.create_from_names(isl.DEFAULT_CONTEXT, set=["a", "b", "c", "d", "e", "z"])
ZERO = (0,) * 7
ONE = (0, 0, 0, 0, 0, 0, 1)
VARIABLES = tuple(tuple(int(i == j) for j in range(7)) for i in range(6))


def add(f, g):
    return tuple(a + b for a, b in zip(f, g))


def sub(f, g):
    return tuple(a - b for a, b in zip(f, g))


def constant(c):
    return (0, 0, 0, 0, 0, 0, c)


@lru_cache(maxsize=32768)
def constraint(f, equality):
    build = isl.Constraint.equality_alloc if equality else isl.Constraint.inequality_alloc
    result = build(isl.LocalSpace.from_space(SPACE)).set_constant_val(f[-1])
    for i, coefficient in enumerate(f[:-1]):
        if coefficient:
            result = result.set_coefficient_val(isl.dim_type.set, i, coefficient)
    return result


def impose(region, f, equality=False):
    """Intersect with f = 0 or f >= 0, returning None for empty sets."""
    if not any(f[:-1]):
        okay = f[-1] == 0 if equality else f[-1] >= 0
        return region if okay else None
    result = region.add_constraint(constraint(f, equality))
    return None if result.is_empty() else result


def templates():
    offsets = set()
    for largest in range(1, 10):
        for smallest in range(1, largest + 1):
            correction = [0] * 10
            correction[9-largest] -= 1
            correction[10-largest] += 1
            correction[smallest] -= 1
            correction[smallest-1] += 1
            assert correction[9] - correction[0] >= -2
            offsets.add(tuple(correction[9-i] - correction[i] for i in range(1, 5)))
    return sorted(offsets)


def initial_state(delta):
    h = list(VARIABLES[:5])
    for i in range(4, 0, -1):
        h.append(add(VARIABLES[i], constant(delta[i-1])))
    h.append(add(VARIABLES[0], VARIABLES[5]))
    region = isl.BasicSet.universe(SPACE)
    for f in h:
        region = impose(region, f)
    return tuple(h), impose(region, add(VARIABLES[5], constant(2)))


def successors(h, region):
    """Return disjoint domains and their full-width image histograms."""
    def walk(left, right, low, high, region, out, largest, smallest, paired):
        if left >= right:
            if largest == 0:
                return  # Repdigits have no period-three orbit.
            # At a shared digit, its left and right remainder each starts
            # from h[left]; subtract the common initial stock once.
            middle = sub(add(low, high), h[left]) if left == right else ZERO
            w = list(out)
            w[9] = add(w[9], middle)
            w[9-largest] = sub(w[9-largest], ONE)
            w[10-largest] = add(w[10-largest], ONE)
            w[smallest] = sub(w[smallest], ONE)
            w[smallest-1] = add(w[smallest-1], ONE)
            if largest == 1:
                region = impose(region, sub(paired, constant(2)))
            if region is not None:
                yield tuple(w), region
            return

        empty_left = impose(region, low, equality=True)
        if empty_left is not None:
            yield from walk(left+1, right, h[left+1], high, empty_left,
                            out, largest, smallest, paired)
        region = impose(region, sub(low, ONE))
        if region is None:
            return

        empty_right = impose(region, high, equality=True)
        if empty_right is not None:
            yield from walk(left, right-1, low, h[right-1], empty_right,
                            out, largest, smallest, paired)
        region = impose(region, sub(high, ONE))
        if region is None:
            return

        gap = right-left
        # On equality, exhaust the left pointer first. Zero on the
        # right will be processed on the next visit if needed.
        for left_first in (True, False):
            condition = sub(high, low) if left_first else sub(sub(low, high), ONE)
            piece = impose(region, condition)
            if piece is None:
                continue
            take = low if left_first else high
            next_out = list(out)
            for i in (gap, 9-gap):
                next_out[i] = add(next_out[i], take)
            if left_first:
                args = (left+1, right, h[left+1], sub(high, low))
            else:
                args = (left, right-1, sub(low, high), h[right-1])
            yield from walk(*args, piece, tuple(next_out),
                            largest or gap, gap, add(paired, take))

    yield from walk(0, 9, h[0], h[9], region, (ZERO,)*10, 0, 0, ZERO)


def returning(region, start, end):
    for f, g in zip(start, end):
        region = impose(region, sub(f, g), equality=True)
        if region is None:
            return None
    return region


def expected_region(delta):
    families = {
        (0,0,0,0): "a >= 1 and z >= 0 and b > z and c > z and e > z and d >= z and (b != c or c != e)",
        (1,-2,1,0): "a = 0 and b = 0 and z = 0 and c >= 2 and d >= 1 and e >= 1",
        (1,0,1,-1): "a = 1 and c = 0 and z = -1 and b >= 0 and e >= 2 and d >= 1",
        (2,-1,0,0): "a = 1 and e = 0 and z = -1 and b >= 0 and c >= 2 and d >= 1",
    }
    if delta not in families:
        return isl.Set.empty(SPACE)
    return isl.Set.read_from_str(isl.DEFAULT_CONTEXT, "{ [a,b,c,d,e,z] : "+families[delta]+" }")


def check(delta):
    h, region = initial_state(delta)
    fixed = isl.Set.empty(SPACE)
    three = isl.Set.empty(SPACE)
    counts = [0, 0, 0]
    for u, r1 in successors(h, region):
        counts[0] += 1
        point = returning(r1, h, u)
        if point is not None:
            fixed = fixed.union(point)
        for v, r2 in successors(u, r1):
            counts[1] += 1
            for w, r3 in successors(v, r2):
                counts[2] += 1
                point = returning(r3, h, w)
                if point is not None:
                    three = three.union(point)
    actual = three.subtract(fixed)
    claimed = expected_region(delta)
    if not actual.is_equal(claimed):
        raise ValueError((delta, actual.subtract(claimed), claimed.subtract(actual)))
    return delta, counts


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--jobs", type=int, default=1)
    args = parser.parse_args()
    shapes = templates()
    assert len(shapes) == 21
    with ProcessPoolExecutor(max_workers=args.jobs) as pool:
        totals = [0, 0, 0]
        for delta, counts in pool.map(check, shapes):
            print(delta, *counts, flush=True)
            totals = [a+b for a, b in zip(totals, counts)]
    print("All 21 exact period-three sets agree, branch totals", *totals)
