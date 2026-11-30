"""Gcd tie test and an inclusive, exact backward walk for arbitrary upper roundings."""
from fractions import Fraction as F
from hashlib import sha256
from math import ceil, floor
from flint import fmpz

a, b = fmpz(3), fmpz(8)
for i in range(6000):
    d = a.gcd(b)
    assert d % (a // d) != 0, i  # equivalent to a not dividing b squared
    a, b = b, -((-b*b)//a)
    if i == 31:
        mid_a, mid_b = int(a), int(b)
for i, v in enumerate([int(a), int(b)], start=6000):
    raw = v.to_bytes((v.bit_length()+7)//8, 'big')
    print(i, v.bit_length(), sha256(raw).hexdigest())

# The first update raises r to 11/4. Use this sharper geometric tail from
# index 32, keeping closed intervals for q and lambda.
qlo = F(mid_b, mid_a)
qhi = qlo + F(4, 7*mid_a)
lamlo = (mid_a - 1/((qlo-1)*F(5,3)))/qhi**32
lamhi = mid_a/qlo**32
assert 0 < lamlo <= lamhi
Amax = 1/qlo**2
Bmax = 1/(qlo-1) + Amax
v = 3
for j in range(6):
    positive = lamhi*(qhi-1/qhi)/qlo**j
    negative = lamlo*(qlo-1/qlo)/qhi**j
    lo = min(v*qlo,v*qhi) - positive - Bmax
    hi = max(v*qlo,v*qhi) - negative + Amax
    print("backward index", -1-j, "outward grid in hundred-thousandths",
          floor(10**5*lo), ceil(10**5*hi))
    if j < 5:
        assert ceil(lo) == floor(hi)
        v = ceil(lo)
    else:
        assert -26 < lo <= hi < -25
