"""Exact certificates for the regular-snake disk transition. Python 3, standard library."""
from fractions import Fraction
from functools import cache, reduce
from math import gcd, lcm


@cache
def coefficients(n, order):
    # Delannoy diagonals and their normalization.
    previous, current = [], [1]
    for step in range(n):
        following = [0] * (step + 2)
        for i, weight in enumerate(current):
            following[i] += weight
            following[i + 1] += weight
        for i, weight in enumerate(previous):
            following[i + 1] += weight
        previous, current = current, following

    # Removing the forced factors leaves n offsets in each translated product.
    # Record the leading coefficients through depth 'order' only.
    total = [0] * (order + 1)
    for i, weight in enumerate(current):
        row = [1] + [0] * order
        for indices in (range(1-i, 1), range(n+3, 2*n+3-i)):
            for j in indices:
                offset = 2*j - n - 3
                for depth in range(order, 0, -1):
                    row[depth] += offset * row[depth-1]
        for depth, value in enumerate(row):
            total[depth] += weight * value
    norm = sum(current)
    return norm, [Fraction(x, norm) for x in total]


def schur_test(n):
    _, coeff = coefficients(n, n)
    scaled = [v * (n+1)**(n-j) for j, v in enumerate(coeff)]
    denominator = lcm(*(v.denominator for v in scaled))
    row = [int(v * denominator) for v in scaled]
    while len(row) > 1:
        lead, last = row[0], row[-1]
        if abs(last) > abs(lead):
            return 'outside'
        if abs(last) == abs(lead):
            raise ArithmeticError('boundary requires a separate test')
        reduced = [lead*x-last*y for x, y in zip(row, reversed(row))][:-1]
        content = reduce(gcd, reduced)
        row = [x // content for x in reduced]
    return 'inside'


def margin(n):
    norm, coeff = coefficients(n, 8)
    powers = [0]
    for j in range(1, 9):
        powers.append(-j*coeff[j] - sum(coeff[i]*powers[j-i] for i in range(1, j)))
    value = norm**4 * (-powers[8] - n*(n+1)**8)
    assert value.denominator == 1
    return value.numerator


def positive(x, y):
    # Exact strict sign of x + y sqrt(2).
    if x >= 0 and y >= 0:
        return x > 0 or y > 0
    if x <= 0 and y <= 0:
        return False
    return x*x > 2*y*y if x > 0 else 2*y*y > x*x


def certify_tail(parity):
    roots = [(577, -408), (17, -12), (1, 0), (17, 12), (577, 408)]
    values = [(margin(2*m + parity), 0) for m in range(9, 9+66)]
    assert positive(*values[0])
    for a, b in roots:
        for _ in range(13):
            x, y = values[0]
            assert (x, y) == (0, 0) or positive(x, y)
            values = [(z-a*x-2*b*y, w-b*x-a*y)
                      for (x, y), (z, w) in zip(values, values[1:])]
    assert values == [(0, 0)]


if __name__ == '__main__':
    for n in range(1, 18):
        assert schur_test(n) == ('inside' if n <= 9 else 'outside')
    for parity in (0, 1):
        certify_tail(parity)
    print('17 finite Schur tests and both 65-step exact tail certificates passed.')
