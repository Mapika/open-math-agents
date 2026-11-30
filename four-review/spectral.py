"""Independent exact-integer short-vector certificate, based on a shifted Gram spectrum."""
import sys
from flint import fmpz, fmpz_mat

d, exponent = map(int, sys.argv[1:])
# Keep all endpoints as dyadic integers, with slack for repeated multiplication.
precision = exponent + 4*d + 40
unit = fmpz(2)**precision
u, v = fmpz(4), fmpz(15)
while u < 2*unit:
    u, v = v, 1 + divmod(v*v, u)[0]
left = (v*unit)//u
right = -((-(v+1)*unit)//u)
assert 3*unit < left <= right < 4*unit
lo = hi = unit
rounding_unit = fmpz(2)**(precision - exponent)
weights = []
for j in range(d+1):
    w = lo//rounding_unit
    assert w*rounding_unit <= lo <= hi < (w+2)*rounding_unit
    weights.append(w)
    lo, hi = lo*left//unit, -((-hi*right)//unit)

L = fmpz_mat([[int(i == j) for j in range(d+1)] + [w] for i,w in enumerate(weights)])
print('integer weights certified', d, exponent, flush=True)
M, U = L.lll(transform=True)
assert U*L == M and abs(U.det()) == 1
print('unimodular basis certified', flush=True)
G = M*M.transpose()
R = 15 * (2**d)
# The Gram spectrum is real. If det(xI+G-R²I) has all positive
# coefficients it cannot vanish for x >= 0. Every eigenvalue of G exceeds R².
negative_shifted_gram = -G
for j in range(d+1):
    negative_shifted_gram[j,j] += R**2
poly = negative_shifted_gram.charpoly()
assert poly.degree() == d+1 and all(c > 0 for c in poly)
print('strict spectral bound by exact coefficient signs', len(poly), flush=True)
