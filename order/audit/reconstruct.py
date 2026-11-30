"""Reconstruct the leading layers directly in the binomial basis; no sampling in m."""
from collections import defaultdict
from functools import cache
from math import comb, factorial
from sympy import ZZ, symbols

# Q = 1+t²/Q-t³/Q²-t⁵/Q⁴ mod t⁶. Multiplying by Q⁴ gives
# Q⁵-Q⁴-t²Q³+t³Q²+t⁵=0 mod t⁶. The derivative at (1,0) is 1.
t = symbols('t')
R = ZZ.poly_ring(t)
v = R.from_sympy(t)
Q = 1+v**2-v**3-v**4+2*v**5
assert not R.rem(Q**5-Q**4-v**2*Q**3+v**3*Q**2+v**5,v**6)
for j in range(6,9):
    residual = Q**5-Q**4-v**2*Q**3+v**3*Q**2+v**5
    Q -= residual.to_dict().get((j,),0)*v**j
assert not R.rem(Q**5-Q**4-v**2*Q**3+v**3*Q**2+v**5,v**9)
kernels = [(Q**2).to_dict(), (-2*v*Q).to_dict(), (v**2).to_dict()]

@cache
def deficit_coeff(i, degree):
    # [z^degree](1+z^14+z^16-z^17+z^19)^(5+s+i), in binom(s,k).
    terms = defaultdict(int)
    if degree < 0:
        return terms
    for a14 in range(degree//14+1):
        for a16 in range((degree-14*a14)//16+1):
            left=degree-14*a14-16*a16
            for a17 in range(left//17+1):
                a19,rem=divmod(left-17*a17,19)
                if rem:
                    continue
                total = a14+a16+a17+a19
                weight = (-1)**a17*factorial(total)//(factorial(a14)*factorial(a16)*factorial(a17)*factorial(a19))
                # Vandermonde's identity for binom(5+s+i,total).
                for k in range(total+1):
                    terms[k] += weight*comb(5+i,total-k)
    return terms

def newton(r,h):
    result = defaultdict(int)
    for i in range(h+1):
        for b,key in enumerate(kernels):
            scalar = int(key.get((h-i,),0))
            for shift in (0,1):
                degree = 18*i-r-b+shift
                for m,val in deficit_coeff(i,degree).items():
                    result[m] += scalar*val
    return [result[i] for i in range(1+max(result,default=0))]

layers = []
for r in range(18):
    for h in range(6):
        coeff = newton(r,h)
        if any(coeff):
            assert coeff[0]>0 and min(coeff)>=0
            print(f"r={r:2}, h={h}, coefficients={coeff}")
            layers.append(h)
            break
    else:
        raise AssertionError(r)
assert layers == [0,0,2,1,1,1,3,2,2,2,4,3,3,3,5,4,3,2]

# Direct formal floor polynomial long division at infinity. t here plays the role of a.
seq = [v,v*v-v+1]
den = [R.one,1-v,-R.one,R.one,R.zero,R.one]+[R.zero]*13+[R.one]
num = {0:v,1:R.one,2:-R.one,4:-R.one,18:-R.one}
for n in range(2,202):
    quotient,rem = divmod(seq[-1]**2,seq[-2])
    if rem and rem.LC<0:
        quotient -= 1
    seq.append(quotient)
for n,g in enumerate(seq):
    assert g.LC == 1
    convolution = sum((den[k]*seq[n-k] for k in range(min(n+1,len(den)))),R.zero)
    assert convolution == num.get(n,R.zero)
print("Direct symbolic floor division reproduces the fraction through index 201.")
# Cross-check the annular sign and power against direct polynomial determinants.
# For n>=90 the bounded w_{n-1} contributes O(a^{1-n}) after division by c_{n-2}.
for n in range(90,len(seq)):
    m,r=divmod(n,18)
    det=seq[n-1]**2-seq[n-2]*seq[n]
    h=layers[r]
    assert seq[n-2].degree()-det.degree() == m-1+h
    co=newton(r,h)
    exact=sum(p*comb(m-5,k) for k,p in enumerate(co))
    assert det.LC == exact
print('All 112 independent determinant leading terms match the annular expansion.')

for r in range(18):
    best = None
    supports = []
    for h in range(9):
        co = newton(r,h)
        while co and co[-1]==0:
            co.pop()
        if not co:
            continue
        score=14*(len(co)-1)-18*h
        if best is None or score>best:
            assert co[-1]>0
            supports.append(h)
            best=score
    assert best==r%2-r
    print(f"r={r:2}, positive record layers={supports}, score={best}")
