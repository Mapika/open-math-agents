"""Finite Herglotz moments for the widened interval at Boyd's (3,8) seed."""
from collections import Counter
from fractions import Fraction as Q
from flint import arb, ctx, fmpq

center = Q(358434470241931315304764921308293085121898046, 10**45)
delta = Q(1,10**45)
slack = Q(1,10**10)
low, high = center-delta, center+delta
assert Q(7,20)<low<high<Q(9,25)
assert 3<high+1/high<low+1/low<4
# Direct finite geometric-series bound, with no Cauchy integral estimates.
error = 2*delta/(1-high) * (low**-68-1)/(1-low)
assert 0 < error < slack
print('Geometric-series perturbation bound',float(error))

a,b=3,8
for i in range(104):
    # Compute ordinary ceiling instead of strict floor-plus-one; check tie freedom.
    nxt = -(b*b//(-a))
    assert (nxt-1)*a < b*b < nxt*a
    a,b=b,nxt
assert low*(b+1)<a and high*b>a
print('Last two terms',a,b)

ctx.prec = 1300
p=arb(fmpq(center.numerator,center.denominator))
L=1+arb(fmpq(slack.numerator,slack.denominator))
count=Counter({0:1})

def cross(a,b):
    return sum((u*v for u,v in zip(a,reversed(b))),arb(0))

def visit(last, g, moments, weights, var, m0):
    n=len(g)
    assert var>0 and n<68
    count[n]+=1
    baseline = p*g[-1] - last/L
    intercept = m0*(m0*baseline + cross(g[1:],moments))
    slope = m0*m0*p/L
    pred = cross(weights,moments)
    lo = int(((pred-var-intercept)/slope).lower().ceil().unique_fmpz())
    hi = int(((pred+var-intercept)/slope).upper().floor().unique_fmpz())
    for k in range(lo,hi+1):
        if n==1 and last==1 and k==0:
            continue
        moment = intercept+slope*k
        ref = (moment-pred)/var
        if abs(ref)>1:
            continue
        assert abs(ref)<1
        w=[x-ref*y for x,y in zip(weights,reversed(weights))]
        visit(k,g+[p*k/L+baseline],moments+[moment],w+[ref],var*(1-ref**2),m0)

for f0 in range(1,int((L/p).upper().floor().unique_fmpz())+1):
    g0=p*f0/L
    assert 0<g0<1
    m0=1/(1-g0)
    visit(f0,[g0],[],[],(1+g0)*m0,m0)
print(sorted(count.items()))
print('Node count',sum(count.values()),'maximum length',max(count))
