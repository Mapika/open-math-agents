"""Integer certificates for the six initial cutoffs in OEIS A340163."""
from fractions import Fraction


def root_bracket(value, degree, scale):
    target = value * scale**degree
    low, high = 0, (value + 1) * scale
    while high - low > 1:
        middle = (high + low) // 2
        if middle**degree <= target:
            low = middle
        else:
            high = middle
    return low, low if low**degree == target else high


def compare(m, n):
    scale = 10**6
    a, b = root_bracket(m, n, scale)
    c, d = root_bracket(m + 1, n, scale)
    rhs = (2**n * m + 2**(n - 1) - 1) * scale**n
    if (a + c)**n >= rhs:
        return True
    if (b + d)**n < rhs:
        return False
    raise AssertionError((m, n, "inconclusive enclosure"))


for n, expected in enumerate([0, 0, 1, 2, 3, 7], 1):
    t = Fraction(n - 1, n) * Fraction(2)**(n - 3)
    assert int(t + Fraction(1, 2)) == expected
    assert compare(expected, n)
    if expected:
        assert not compare(expected - 1, n)
    print(n, expected)
