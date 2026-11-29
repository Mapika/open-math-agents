from fractions import Fraction
from itertools import product
from math import gcd

s_num, s_den = 63, 80
lo = {2: Fraction(579347,10**6), 3: Fraction(420985,10**6)}
hi = {2: Fraction(579348,10**6), 3: Fraction(420986,10**6)}
for m in (2, 3):
    assert lo[m]**s_den * m**s_num < 1 < hi[m]**s_den * m**s_num
assert lo[2] + lo[3] > 1

count = [0]*11
for word in product((2,3), repeat=10):
    a, b = 1, 0
    for m in word:
        a, b = m*a, m*b+1
    if (1-b) % gcd(a,8) == 0:
        count[word.count(2)] += 1
weighted = sum(c*hi[2]**j*hi[3]**(10-j) for j,c in enumerate(count))
upper = hi[2]*hi[3] + hi[3]**3*weighted
assert Fraction(4005,1000)*upper < 1
print('allowed suffixes by number of 2s:', count)
print('upper bound on the weighted sum:', float(upper))
print('lower bound on reciprocal:', float(1/upper))
