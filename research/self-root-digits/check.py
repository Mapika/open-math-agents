"""Rational separation and the two small decimal blocks for A334168."""
from fractions import Fraction

# log(10) = 2 atanh(9/11). Bound the positive tail by a geometric series.
z = Fraction(9, 11)
terms = 180
lo = sum(2 * z**(2*j + 1) / (2*j + 1) for j in range(terms))
hi = lo + 2*z**(2*terms + 1) / ((2*terms + 1)*(1-z*z))
N = 10**9
p, q = lo.limit_denominator(10**11).as_integer_ratio()
assert q > N
assert max(abs(q*lo-p), abs(q*hi-p)) < Fraction(1, 2*N)
assert Fraction(9*16**2, 10**16) < Fraction(1, 2*q)
print("p, q =", p, q)
for n in range(2, 16):
    b = (n*lo).__floor__()
    err = Fraction(9*n*n, 10**n)
    assert b+err < n*lo <= n*hi < b+1-err
# t=10, f_t(12) has floor 12, as does f_t(10).
assert 12**12 <= 12*10**12 < 13**12
assert 12**10 <= 10**11 < 13**10
assert 2 < lo < hi < 3
print("All exact interval and integer checks passed.")
