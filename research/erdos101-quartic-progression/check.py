"""Compare actual line incidences with the sphere bijection."""
from collections import defaultdict
from itertools import combinations
from math import gcd, isqrt


def direct_lines(points):
    pairs = defaultdict(int)
    for (a, fa), (b, fb) in combinations(points, 2):
        dx, dy = b - a, fb - fa
        common = gcd(dx, dy)
        dx, dy = dx // common, dy // common
        pairs[(dx, dy, dx * fa - dy * a)] += 1
    assert all(count in (1, 3, 6) for count in pairs.values())
    return sum(count == 6 for count in pairs.values())


def sphere(m):
    signed = range(-isqrt(m), isqrt(m) + 1)
    total = good = 0
    for u in signed:
        for v in signed:
            rem = m - u * u - v * v
            if rem < 0:
                continue
            w = isqrt(rem)
            if w * w == rem:
                multiplicity = 1 if w == 0 else 2
                total += multiplicity
                if len({abs(u), abs(v), w}) == 3:
                    good += multiplicity
    return total, good


if __name__ == '__main__':
    cases = lines = 0
    for m in range(1, 351):
        radius = isqrt(3 * m)
        points = [(a, a**4 - 2*m*a*a) for a in range(-radius, radius+1)]
        actual = direct_lines(points)
        assert 24 * actual == sphere(m)[1], m
        cases += 1
        lines += actual
    xs = range(12)
    upper_cases = 0
    for s in range(4, 41):
        for t in range(-8, 121, 2):
            actual = direct_lines([(x, x**4-s*x**3+t*x*x) for x in xs])
            if actual:
                D = 3*s*s-8*t
                assert 0 < D <= 12*(len(xs)-1)**2
                assert 24*actual <= sphere(D)[0]
            upper_cases += 1
    print(f'{cases} exact sphere counts, {lines} four-point lines, {upper_cases} upper-bound checks')
