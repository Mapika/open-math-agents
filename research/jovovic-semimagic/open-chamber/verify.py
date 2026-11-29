"""Exact Newton expansion and generating-function arithmetic for the open chamber."""
from itertools import product
from math import comb
from fractions import Fraction


def truncated_rectangle(u, v):
    return u * (u + 1) * (3*v - u + 1) // 6


def weight(u, v, w):
    A, B, C = u, u + v + 1, u + v + w + 2
    return (A * B * C + truncated_rectangle(A, B) +
            truncated_rectangle(A, C) + truncated_rectangle(B, C))


def difference(i, j, k):
    return sum((-1)**(i+j+k-a-b-c)*comb(i, a)*comb(j, b)*comb(k, c)*weight(a, b, c)
               for a, b, c in product(range(i+1), range(j+1), range(k+1)))


# Each side times (1-x^3)^4 (1-x^2)^4 (1-x)^4 is a polynomial of degree <=42.
terms = [(i, j, k, difference(i, j, k)) for i, j, k in product(range(4), repeat=3) if i+j+k <= 3]
numerator = [2, 7, 16, 40, 81, 104, 100, 85, 60, 29, 11, 4, 1]
for x in range(2, 45):
    series = sum(Fraction(h*x**(6+3*i+2*j+k), (1-x**3)**(i+1)*(1-x**2)**(j+1)*(1-x)**(k+1))
                 for i, j, k, h in terms)
    rhs = x**6*sum(a*x**i for i, a in enumerate(numerator))
    assert series*(1-x)**6*(1+x)**4*(1+x+x**2)**4 == rhs
print("Open chamber polynomial identity verified at 43 distinct points")
