"""Exact arithmetic for the truncated prime valuations in countSigmaLe."""
from fractions import Fraction
from math import prod

data = [(2, 4), (3, 3), (5, 2), (7, 1), (11, 1), (13, 1), (17, 1)]

def local(p, a):
    total = Fraction(0)
    sigma = 0
    for i in range(a + 1):
        sigma += p**i
        w = 1 if i == a else Fraction(p - 1, p)
        total += Fraction(w, sigma)
    return total

c = prod(local(p, a) for p, a in data)
error = Fraction(prod(2*a+1 for _, a in data) - 1, 2)
print("M =", prod(p**e for p, e in data))
print("local coefficients =", [str(local(p,a)) for p,a in data])
print("C =", c, "additive error =", error)
assert c < Fraction(682018, 10**6)
assert error == 12757
assert c + error/300_000_000 < Fraction(682061, 10**6)
