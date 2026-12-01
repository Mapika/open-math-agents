"""Replay the rational inequalities and the exceptional rows in unit_circle.md."""
from fractions import Fraction as Q
from math import comb, prod


def literal_row(n):
    fib = [0, 1]
    while len(fib) <= n:
        fib.append(fib[-2] + fib[-1])
    row = []
    for k in range(n + 1):
        value = Q(prod(fib[n - k + 1:n + 1]), prod(fib[1:k + 1]))
        assert value.denominator == 1
        row.append(int(value))
    return row


def quadratic_bound(m):
    row = literal_row(2 * m)
    assert row == row[::-1]
    ratios = [Q(row[m - j], row[m]) for j in range(m + 1)]
    a, b = ratios[1:3]
    u = min(1, a / (4 * b))
    return u, 1 - 2 * a * u + 2 * b * (2 * u * u - 1) - 2 * sum(ratios[3:])


a, b = Q(8, 13), Q(13, 21)
assert a <= 1 / (1 + b) <= 1 / (1 + a) <= b <= Q(5, 8)
assert Q(61, 100) < a <= b < Q(62, 100)
assert Q(14, 100) < a**4 <= b**4 < Q(15, 100)
assert Q(5, 8)**5 < Q(1, 10)
assert Q(61, 100) > 4 * Q(15, 100)
assert 2 * Q(15, 100) / 9 == Q(1, 30)
assert 1 - 2 * Q(62, 100) + 2 * Q(14, 100) - Q(1, 30) == Q(1, 150)

for m, expected in {
    2: (Q(3, 4), Q(7, 24)),
    4: (1, Q(69, 910)),
    5: (1, Q(173, 17017)),
    6: (1, Q(5312, 149787)),
}.items():
    assert quadratic_bound(m) == expected
assert literal_row(2) == [1, 1, 1]
assert literal_row(6) == [1, 8, 40, 60, 40, 8, 1]

# Expand x^3 q(x+1/x) from the binomial theorem.

cubic = [44, 37, 8, 1]
expanded = [0] * 7
for k, coefficient in enumerate(cubic):
    for j in range(k + 1):
        expanded[3 - k + 2 * j] += coefficient * comb(k, j)
assert expanded == literal_row(6)
assert [sum(c * y**k for k, c in enumerate(cubic)) for y in (-2, -1)] == [-6, 14]
assert 16**2 - 4 * 3 * 37 < 0
print("Verified exact estimates, four finite lower bounds, and the two exceptional rows.")
