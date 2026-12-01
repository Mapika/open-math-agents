"""Recheck the degree-12 specialization using additive compound matrices.

Run with Python and SymPy. This uses no code from diagonal.py and does not
use a quartic resolvent to represent the six pair sums.
"""
from itertools import combinations

import sympy as sp


def signed_interval_terms(x, last):
    terms = [sp.Integer(1)]
    for n in range(1, last + 1):
        terms.append(sp.expand(sum(
            (1 if length == 1 else 2 * (-1)**(length - 1))
            * (2 * x**length + 3) * terms[n - length]
            for length in range(1, n + 1)
        )))
    return terms


def residue_matrix(integrand, polynomial, x):
    """Multiplication by the residue in Q[x]/(polynomial), on 1,x,... ."""
    num, den = sp.fraction(sp.cancel(polynomial * integrand))
    inv = sp.invert(den * sp.diff(polynomial, x), polynomial, x)
    residue = sp.rem(num * inv, polynomial, x)
    d = sp.degree(polynomial, x)
    columns = [sp.Poly(sp.rem(residue * x**j, polynomial, x), x) for j in range(d)]
    return sp.Matrix(d, d, lambda i, j: columns[j].nth(i))


def additive_exterior_square(matrix):
    """Action v^w -> Mv^w + v^Mw, with eigenvalues m_i + m_j for i<j."""
    pairs = list(combinations(range(matrix.rows), 2))
    result = sp.zeros(len(pairs))
    for col, (a, b) in enumerate(pairs):
        for k in range(matrix.rows):
            if k != b:
                row = pairs.index(tuple(sorted((k, b))))
                result[row, col] += matrix[k, a] * (1 if k < b else -1)
            if k != a:
                row = pairs.index(tuple(sorted((a, k))))
                result[row, col] += matrix[k, b] * (1 if a < k else -1)
    return result


def check():
    x, t, y = sp.symbols("x t y")

    def weight(w):
        return w * (1 - w) / (1 + w)

    # Specialize the interval generating function at u=2, v=3.
    denominator, _ = sp.cancel(1 - 2*weight(x*t) - 3*weight(t)).as_numer_denom()
    den = sp.Poly(denominator, t)
    a, b, c = [sp.cancel(-den.nth(i) / den.nth(0)) for i in (1, 2, 3)]
    companion = sp.Matrix([[a, b, c], [1, 0, 0], [0, 1, 0]])
    pairs = list(combinations(range(3), 2))
    exterior = sp.Matrix(3, 3, lambda i, j: companion.extract(pairs[i], pairs[j]).det())
    cross = (sp.eye(3) - t * exterior).det()
    squares = 1 - (a*a + 2*b)*t + (b*b - 2*a*c)*t**2 - c*c*t**3
    D = sp.Poly(sp.expand(cross * squares), t)
    A = 16*x**4 - 74*x**3 + 49*x**2 - 116*x + 36
    B = -44*x**2 - 115*x - 102
    assert sp.cancel(squares.subs(t, 2/x) * x**2 - A) == 0
    assert sp.cancel(cross.subs(t, 2/x) * x - B) == 0
    assert sp.Poly(A*B, x).is_sqf and (A*B).subs(x, 0) != 0

    H = signed_interval_terms(x, 12)
    for e in range(2):
        coeffs = [sp.expand(sum(
            D.nth(j) * H[n + e - j] * H[n - j] for j in range(min(n, 6) + 1)
        )) for n in range(12)]
        assert all(value == 0 for value in coeffs[6:])
        numerator = sum(coeffs[i] * (2/x)**i for i in range(6))
        integrand = sp.cancel(numerator / (D.as_expr().subs(t, 2/x) * x**(1 + e)))
        zero = sp.residue(integrand, x, 0)
        assert zero == [0, sp.Rational(1, 6)][e]
        W = additive_exterior_square(residue_matrix(integrand, A, x))
        V = residue_matrix(integrand, B, x)
        whole = (sp.kronecker_product(W, sp.eye(2))
                 + sp.kronecker_product(sp.eye(6), V) + zero * sp.eye(12))
        characteristic = sp.Poly(whole.charpoly(y).as_expr(), y)
        assert characteristic.degree() == 12 and characteristic.is_irreducible
        print(f"Parity {e}, residue at zero {zero}, irreducible degree 12")


if __name__ == "__main__":
    check()
