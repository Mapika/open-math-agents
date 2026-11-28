"""Certify all repeated sine quotients of multiplicity at least three on the 1/840 grid.

The accompanying proof shows why every unrestricted triple occurs on this grid.
Only the Python standard library and exact integer arithmetic are used.
"""
from collections import defaultdict
from fractions import Fraction
from functools import cache
from itertools import combinations
from math import isqrt

GRID = 840
ORDER = 2 * GRID
FIELDS = [(168001681, 140841542), (336003361, 109024045)]


def residue_sines(p, root):
    assert all(p % divisor for divisor in range(2, isqrt(p) + 1))
    assert pow(root, ORDER, p) == 1
    assert all(pow(root, ORDER // prime, p) != 1 for prime in (2, 3, 5, 7))
    values = [(pow(root, a, p) - pow(root, -a, p)) % p for a in range(GRID // 2)]
    return values, [0] + [pow(v, -1, p) for v in values[1:]]


def trim(poly):
    while poly and poly[-1] == 0:
        poly.pop()
    return poly


def divide_monic(poly, divisor):
    poly = trim(poly.copy())
    quotient = [0] * max(0, len(poly) - len(divisor) + 1)
    while len(poly) >= len(divisor):
        shift = len(poly) - len(divisor)
        scale = poly[-1]
        quotient[shift] = scale
        for index, coeff in enumerate(divisor):
            poly[index + shift] -= scale * coeff
        trim(poly)
    return quotient, poly


@cache
def cyclotomic(n):
    poly = [-1] + [0] * (n - 1) + [1]
    for divisor in range(1, n):
        if n % divisor == 0:
            poly, remainder = divide_monic(poly, cyclotomic(divisor))
            assert not remainder
    return poly


def difference_product(a, b, c, d):
    # (z^a-z^-a)(z^d-z^-d) - (z^b-z^-b)(z^c-z^-c)
    poly = [0] * ORDER
    for sign, x, y in [(1, a, d), (-1, b, c)]:
        for sx in [-1, 1]:
            for sy in [-1, 1]:
                poly[(sx * x + sy * y) % ORDER] += sign * sx * sy
    return poly


def main():
    tables = [residue_sines(*field) for field in FIELDS]
    groups = defaultdict(list)
    for a, b in combinations(range(1, GRID // 2), 2):
        key = tuple(v[a] * inv[b] % p for (v, inv), (p, _) in zip(tables, FIELDS))
        groups[key].append((a, b))
    triples = sorted(group for group in groups.values() if len(group) >= 3)
    assert len(triples) == 5 and all(len(group) == 3 for group in triples)
    for group in triples:
        (a, b), *rest = group
        for c, d in rest:
            _, remainder = divide_monic(difference_product(a, b, c, d), cyclotomic(ORDER))
            assert not remainder
        print(' '.join(f'({Fraction(i, GRID)},{Fraction(j, GRID)})' for i, j in group))
    print(f'Checked {sum(map(len, groups.values()))} pairs and all five triples.')


if __name__ == '__main__':
    main()
