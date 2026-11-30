"""Directed Arb tests at both ends of a packet, independent of fixed-point filters."""
from flint import arb, arb_poly, arb_series, ctx
from math import comb
from sys import argv

ctx.prec = int(argv[1]) if len(argv) > 1 else 768
ctx.cap = 12
M = 6852224
D = {0: 1, 1: -5, 2: -1, 3: 1, 5: 1, 23: 1, 1131: 1}
r = arb(1000605424862) / 10**12
# Bracket the positive root of D in (1/6,1/5), using dyadic endpoints.
lo, hi = arb(3)/16, arb(13)/64
for _ in range(ctx.prec-20):
    mid = (lo + hi)/2
    v = sum(d*mid**l for l,d in D.items())
    if v > 0:
        lo = mid
    else:
        assert v < 0
        hi = mid
u = lo.union(hi)
beta = u/r

# Expand R(r*(beta+x)) directly through the removable singularity in D/(1-z/u).
R0 = arb_series([-u*r**i*sum(comb(l,i+1)*d*u**(l-i-1)
                              for l,d in D.items() if l>i) for i in range(10)])
Z = arb_series([beta,1])
T0 = 1+r*Z
for k in range(1,12):
    T0 /= R0
    if k < 3:
        continue
    for h in range(1,k-1):
        # The zero Laurent coefficient is the (h-1)-jet of z^(h-1)T at beta.
        y = (Z**(h-1)*T0)[h-1]
        assert y > arb(2)**-90
    print('k',k,'Y(0)',y.str(12),flush=True)

# For the nonnegative coefficients remove all principal parts at beta.
# Independently recover the last coefficient by odd/even rational decimation.
def mirror(f):
    return arb_poly([(-c if i%2 else c) for i,c in enumerate(f.coeffs())])

def bostan_mori(P,Q,n):
    while n:
        Qneg = mirror(Q)
        P = arb_poly((P*Qneg).coeffs()[n%2::2])
        Q = arb_poly((Q*Qneg).coeffs()[::2])
        n //= 2
    return P[0]/Q[0]

X = arb_poly([0,1])
coef = [arb(0)]*1131
p = arb(0)
for i in reversed(range(1131)):
    p = (p-D.get(i+1,0))*u
    coef[i] = p*r**i
R = arb_poly(coef)
for k in map(int,argv[2:]):
    h = k-2
    den = R**k
    local = Z**h*(1+r*Z)/R0**k
    principal = sum((X-beta)**j * local[j] for j in range(h))
    pol = (X**h*(1+r*X)-principal*den).coeffs()
    # Synthetic division by X-beta starting at its leading term.
    for _ in range(h):
        quotient = [arb(0)]*(len(pol)-1)
        prev = arb(0)
        for i in reversed(range(len(quotient))):
            prev = pol[i+1]+beta*prev
            quotient[i] = prev
        assert (pol[0]+beta*prev).contains(0)
        pol = quotient
    P = arb_poly(pol)
    assert (P[0]/den[0]).overlaps((Z**(h-1)*(1+r*Z)/R0**k)[h-1])
    y = bostan_mori(P,den,M-1)
    print('k',k,'Y(M-1)',y.str(20),flush=True)
    assert y > arb(2)**-90
