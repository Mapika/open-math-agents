"""Verify the symbolic certificates and the Chebyshev decomposition on source posets."""
from fractions import Fraction
from itertools import product
from math import comb

import sympy as sp

from generalized_snake_swap import order_values, snake


def check_certificates():
    a, b = sp.symbols('a b')
    m = a + b
    r = lambda x: 2*x/(2*x + 1)
    s = lambda x: 4*x*(x - 1)/((2*x + 1)*(2*x - 1))
    first = 1 - (m + 2)*(r(a) + r(b))/(4*m)
    first_num = 4*a*b*(a + b) + 2*(a*a + b*b) + (a - b)**2
    assert sp.cancel(first - first_num/(2*m*(2*a + 1)*(2*b + 1))) == 0
    second = (1 - (m + 2)*(r(a) + r(b))/(2*m)
              + (m + 1)*(m + 2)*(s(a) + 2*r(a)*r(b) + s(b))/(16*m*(m - 1)))
    shift = sp.symbols('M')
    boundary = 3*(3*shift**2 + 9*shift + 8)/(4*(2*shift + 3)*(2*shift + 5))
    assert sp.cancel(second.subs({a: 0, b: shift + 2}) - boundary) == 0
    denom = 4*m*(m - 1)*(2*a - 1)*(2*a + 1)*(2*b - 1)*(2*b + 1)
    total = a + b - 2
    pair = (a - 1)*(b - 1)
    interior = (15*total**4 + 30*total**3 + 45*total**2 + 30*total
                + (40*total**3 + 60*total**2 + 156*total + 112)*pair
                + 16*(total**2 - total + 4)*pair**2)
    assert sp.cancel(denom*second - interior) == 0


def transform(h, n):
    # The coefficient at index n+j is 4**n times the Laurent coefficient at y**j.
    result = [0] * (2*n + 1)
    for i, count in enumerate(h):
        for a in range(2*i + 1):
            for b in range(2*(n - i) + 1):
                result[a + b] += count * (-1)**a * comb(2*i, a) * comb(2*(n-i), b)
    return result


def check_word(word):
    n = len(word) + 1
    d = 2*n + 2
    weak = order_values(snake(word), d + 1)
    values = weak[1:]  # L(x)=Omega(x+1).
    h = [sum((-1)**j * comb(d + 1, j) * values[i-j] for j in range(i + 1))
         for i in range(d + 1)]
    assert any(h) and h[n] and not any(h[n+1:])
    fourier = transform(h[:n+1], n)
    assert fourier == fourier[::-1] and min(fourier) >= 0 and fourier[-1] > 0
    alpha = [Fraction(fourier[n+j] * (1 if j == 0 else 2), 4**n) for j in range(n + 1)]
    recovered = [Fraction(0)] * (d + 1)
    for j, weight in enumerate(alpha):
        if not weight:
            continue
        p = n + 3 - j
        plus, minus = 2*j + p, p
        for top, other in ((plus, minus), (minus, plus)):
            for a in range(1, top + 1):
                r = top - a
                factor = Fraction(comb(other+r-1, r), 2**(other+r))
                for x in range(d + 1):
                    recovered[x] += weight * factor * comb(2*x + a - 1, a - 1)
    assert values == recovered, word
    return d + 1


if __name__ == '__main__':
    check_certificates()
    checks = 0
    words = 0
    for length in range(8):
        for letters in product('LR', repeat=length):
            checks += check_word(''.join(letters))
            words += 1
    print(f'Symbolic certificates verified; {checks} direct Ehrhart values matched across {words} words.')
