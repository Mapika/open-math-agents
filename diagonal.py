"""Exact degree check for the two algebraic inputs to OEIS A110128.

Run with Python and SymPy. All resultants and factorizations use exact arithmetic.
"""
from math import factorial

import sympy as sp
from sympy.polys.rings import ring


def cubic(x, u, v):
    m = u*x + v
    return m-x-1, -x+u*x-u*x*x+v*x-v, -x*m


def lists(x, u, v, last):
    a, b, c = cubic(x, u, v)
    terms = [1, u*x+v, a*(u*x+v)+b+x]
    for _ in range(3, last+1):
        terms.append(a*terms[-1] + b*terms[-2] + c*terms[-3])
    return terms


def check_counts():
    # Matsuo's independently computed table: https://oeis.org/A110128/b110128.txt
    benchmark = [1, 1, 2, 4, 16, 44, 200, 1288, 9512, 78652, 744360,
                 7867148, 91310696, 1154292796, 15784573160, 232050062524,
                 3648471927912, 61080818510972, 1084657970877416,
                 20361216987032284, 402839381030339816]
    R, x, u, v = ring('x,u,v', sp.ZZ)
    terms = lists(x, u, v, (len(benchmark)+1)//2)
    terms[0] = R.one
    for n, expected in enumerate(benchmark):
        h, e = divmod(n, 2)
        poly = terms[h+e]*terms[h]
        count = sum(coefficient*factorial(i)*factorial(j)
                    for (power, i, j), coefficient in poly.items() if power == h+e)
        assert count == expected, n


def monic_image(T, value, t):
    x, = T.gens
    return sp.Poly(sp.resultant(T.as_expr(), t-value.as_expr(), x), t).monic()


def check_degrees():
    x, t, y = sp.symbols('x t y')
    u, v, z = 2, 3, 2
    a, b, c = cubic(x, u, v)
    d1 = [1, -a*a-2*b, b*b-2*a*c, -c*c]
    d2 = [1, b, a*c, -c*c]
    d = [sp.expand(sum(d1[k]*d2[i-k] for k in range(max(0, i-3), min(i, 3)+1)))
         for i in range(7)]

    def substitute_t(coeffs):
        return sum(coeff*(z/x)**i for i, coeff in enumerate(coeffs))

    A = sp.Poly(sp.cancel(x*x*substitute_t(d1)), x, domain=sp.QQ)
    B = sp.Poly(sp.cancel(x*substitute_t(d2)), x, domain=sp.QQ)
    assert (A.degree(), B.degree()) == (4, 2)
    assert (A*B).is_sqf and A.eval(0)*B.eval(0) != 0
    terms = list(map(sp.expand, lists(x, u, v, 6)))
    for e in [0, 1]:
        numer = [sp.expand(sum(d[k]*terms[i-k+e]*terms[i-k] for k in range(i+1)))
                 for i in range(6)]
        r = sp.cancel(x**(2-e)*substitute_t(numer)/(A.as_expr()*B.as_expr()))
        c0 = sp.residue(r, x, 0)
        polys = []
        for T in (A, B):
            p, q = map(lambda value: sp.Poly(value, x, domain=sp.QQ),
                       sp.fraction(sp.cancel(r*T.as_expr())))
            values = (p*(q*T.diff()).invert(T)).rem(T)
            polys.append(monic_image(T, values, t))
        quartic, quadratic = polys
        _, m1, s2, m3, s4 = quartic.all_coeffs()
        s1, s3 = -m1, -m3
        Y = s2 - t*(s1-t)
        pairs = Y**3 - s2*Y**2 + (s1*s3-4*s4)*Y - (s1*s1*s4+s3*s3-4*s2*s4)
        resultant = sp.resultant(pairs.subs(t, y-t-c0), quadratic.as_expr(), t)
        polynomial = sp.Poly(resultant, y, domain=sp.QQ).monic()
        assert polynomial.degree() == 12 and polynomial.is_irreducible
        print(f'e={e}: residue at zero {c0}, irreducible specialized degree 12')


if __name__ == '__main__':
    check_counts()
    print('Integer counts agree for n=0..20')
    check_degrees()
