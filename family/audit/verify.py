"""Reconstruct the certificate from D by polynomial division and interval Horner."""
from fractions import Fraction
from sympy import Poly, symbols, ZZ

x, y = symbols("x y")
R = ZZ.poly_ring(y)
# Work backwards from the highest power, cancelling division by (1 - x/y).
den = [1, None, -1, 0, 1, 1, 1, 1]
r = [R.zero] * 8
for i in range(7, 1, -1):
    r[i - 1] = R.from_sympy(y) * (r[i] - R(den[i]))
r[0] = R.one
assert R.to_sympy(r[1]) == y-y**3-y**4-y**5-y**6
w = [R.one]
for n in range(1,21):
    w.append(-sum((r[j] * w[n-j] for j in range(1,min(6,n)+1)),R.zero))

def positive(P):
    coeff = Poly(R.to_sympy(P),y).all_coeffs()
    # Remove factors y which are strictly positive in the open interval.
    while coeff and coeff[-1] == 0:
        coeff.pop()
    assert coeff
    coeff = list(map(int,coeff))
    stack = [(Fraction(0),Fraction(1,4),0)]
    depth = 0
    while stack:
        lower,upper,level = stack.pop()
        low = high = 0
        for c in coeff:
            low = low*(lower if low>=0 else upper)+c
            high = high*(upper if high>=0 else lower)+c
        if low > 0:
            depth = max(depth, level)
            continue
        assert level < 20, (P,lower,upper,low,high)
        middle = (lower+upper)/2
        stack.extend([(lower,middle,level+1),(middle,upper,level+1)])
    return depth

tests = [1+w[1]]
for g in w[2:15]:
    tests.extend([g,1-2*g])
for n in range(5,18):
    d = R.exquo(w[n+2],R.from_sympy(y))-w[n+3]
    tests.extend([d,7-8*d])
depths = [positive(P) for P in tests]
print(f"{len(tests)} interval proofs, max binary subdivision depth {max(depths)}.")

t = symbols("t")
S = ZZ.poly_ring(t)
a = S.from_sympy(t+4)
# Use F/(1-xF) directly, including its nonzero numerator terms.
f = [a,S.one,S.zero,-S.one,-S.one,-S.one,-S.one]
c = []
for n in range(7):
    c.append(f[n]+sum((f[n-j-1]*c[j] for j in range(n)),S.zero))
for n in range(5):
    det = c[n+1]**2-c[n]*c[n+2]
    for v in [det,c[n]-det]:
        p = Poly(S.to_sympy(v),t)
        assert p.TC()>0 and min(p.all_coeffs())>=0
    print(f"n={n}: remainder = {S.to_sympy(det)}")

for a0 in range(1,41):
    f0 = [a0,1,0,-1,-1,-1,-1]
    direct = [a0,a0*a0+1]
    candidate = []
    for n in range(301):
        if n>=2:
            direct.append(direct[-1]**2//direct[-2])
        candidate.append((f0[n] if n<len(f0) else 0)+sum(f0[k]*candidate[n-k-1] for k in range(min(n,7))))
    first = next(((n,p,b) for n,(p,b) in enumerate(zip(candidate,direct)) if p!=b),None)
    if a0 <= 3:
        assert first==[(2,3,4),(6,345,346),(6,3765,3766)][a0-1]
        print(f"a={a0}: first mismatch {first}")
    else:
        assert first is None
print("Integer orbits compared through n=300 for 1<=a<=40.")
