"""Exact rational certificate for Ripà's prime and ordinary zeta leading digit problem."""
from fractions import Fraction
from math import gcd

N = 10**16
Q = 1876500469327782617
H = 564882928145201079


def log_interval(v, terms=400):
    """Enclose log(v) using twice the positive atanh series at (v-1)/(v+1)."""
    t = Fraction(v - 1, v + 1)
    t2 = t * t
    power = t
    lower = Fraction(0)
    for j in range(terms):
        lower += 2 * power / (2 * j + 1)
        power *= t2
    remainder = 2 * power / ((2 * terms + 1) * (1 - t2))
    return lower, lower + remainder


def log10_interval(v):
    lower, upper = log_interval(v)
    base_lower, base_upper = log_interval(10)
    return lower / base_upper, upper / base_lower


def check():
    assert gcd(H, Q) == 1 and N + 3 < Q
    low, high = log10_interval(2)
    assert max(abs(Q * low - H), abs(Q * high - H)) < Fraction(1, 10**18)
    for digit in (3, 6, 7, 9):
        low, high = log10_interval(digit)
        integer = (Q * low).__floor__()
        assert integer + Fraction(1, 5) < Q * low <= Q * high < integer + Fraction(4, 5)
    assert Fraction(N + 3, 10**18) < Fraction(1, 10)
    assert 2 * Fraction(2, 3)**128 < Fraction(1, 10 * Q)
    for n in range(10, 128):
        power = 5**n
        digits = str(power)
        boundary = (int(digits[0]) + 1) * 10**(len(digits) - 1)
        assert 3**n * (n - 1) * (boundary - power) > 2**n * (n + 2) * power
    print('Verified 118 small exponents, the rational separation bound through 10^16, and its overlap at 128.')


if __name__ == '__main__':
    check()
