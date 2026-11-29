"""An exact Hermite polynomial certificate for the A172572 recurrence, over Q(n)."""
import sympy as s
from math import comb
n,x=s.symbols('n x')
C=[
20250*(n+1)*(3*n+1)*(3*n+2)*(3*n+4)*(3*n+5)*(3*n+7)*(3*n+8)*(62*n**2+341*n+470),
-9*(3*n+4)*(3*n+5)*(3*n+7)*(3*n+8)*(31372*n**5+313720*n**4+1227805*n**3+2354425*n**2+2220988*n+827860),
-9*(n+2)*(3*n+7)*(3*n+8)*(5084*n**6+68634*n**5+383756*n**4+1137319*n**3+1884032*n**2+1653960*n+601185),
(n+2)*(n+3)**5*(2*n+5)*(62*n**2+217*n+191)]
W=[s.cancel(c*s.rf(3*n+1,3*i)/s.rf(n+1,i)**6) for i,c in enumerate(C)]
common=s.lcm([w.as_numer_denom()[1] for w in W])
W=[s.cancel(w*common) for w in W]
common2=s.gcd_list(W)
W=[s.cancel(w/common2) for w in W]
ab=[(s.Integer(1),s.Integer(0)),(x,-n)]
for i in range(1,3):
    ab.append(tuple(x*b-(n+i)*a for a,b in zip(ab[i-1],ab[i])))
S={}
for k in range(7):
    h=s.Poly(sum(c*comb(6,k)*a**(6-k)*b**k for c,(a,b) in zip(W,ab)),x)
    for (d,),v in h.terms():S[k,d]=v
Q={}
def get(table,k,j):
    return table.get((k,j),0)
def residual(k,j):
    return get(S,k,j)-(j+1)*get(Q,k,j+1)-(k-1)*get(Q,k,j-1)-(7-k)*n*get(Q,k-1,j)+(k+1)*get(Q,k+1,j)
for j in range(18,0,-1):
    b0=-residual(0,j)
    b2=residual(2,j)
    Q[1,j]=s.cancel((get(S,1,j-1)-6*n*b0+2*b2)/(j+4*n))
    for k in (0,2,3,4,5,6):Q[k,j-1]=s.cancel(residual(k,j)/(k-1))
Q[1,0]=s.cancel(-residual(0,0))
for k in range(7):
    for j in range(20):assert s.cancel(residual(k,j))==0,(k,j,s.factor(residual(k,j)))
print('Verified Q(n)[x,u,v] identity at all 140 coefficients; clearing denominator =',s.factor(common/common2))
print('nonzero certificate monomials:',sum(v!=0 for v in Q.values()),'nonconstant denominators:',{s.factor(v.as_numer_denom()[1]) for v in Q.values() if v!=0 and v.as_numer_denom()[1].has(n)})
