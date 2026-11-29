from fractions import Fraction
from math import isqrt

def prime(n):
    return n >= 2 and all(n % d != 0 for d in range(2, isqrt(n) + 1))

def square(q):
    return isqrt(q.numerator)**2 == q.numerator and isqrt(q.denominator)**2 == q.denominator

s = Fraction(0)
solutions = []
for n in range(1, 101):
    s += Fraction(1, n*n)
    if square(s):
        solutions.append(n)
assert solutions == [1, 3]

n = 101
witnesses = []
while n < 24_000_000_000:
    p = n // 2
    p -= (p - 2) % 5
    while p > n // 3 and not prime(p):
        p -= 5
    assert p > 5 and p % 5 == 2 and prime(p) and 2*p <= n < 3*p
    witnesses.append(p)
    n = 3*p
print('finite witnesses:', witnesses)
print('first uncovered index:', n)
