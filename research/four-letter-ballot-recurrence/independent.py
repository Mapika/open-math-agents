#!/usr/bin/env python3
"""Independent exact recurrence replay for Heinz's A215562.
Run alongside recurrence.json with SymPy and python-flint available.
The default 142 interpolation parameters suffice for the degree-141 bound.
The logarithmic Jacobian is computed in all four original coordinates.
"""
import sympy as S
from itertools import permutations
a,b,c,d,x,y,z=S.symbols('A B C D x y z')
f=(1+b*d)*(1+a*c)
vars=(a,b,c,d)
numer=(a*(1-b*d)-b*c*c,b,c*(1-b*d)-d*a*a,d)
# Jacobian for transformation independent variables: rows dlog(marker), columns dlog(capital)
mat=S.Matrix([[vars[j]*(S.diff(numer[i],vars[j])*f - numer[i]*S.diff(f,vars[j])) for j in range(4)] for i in range(4)])
from sympy.polys.matrices import DomainMatrix
# Specialize via A=1, C=y, B=z/y², D=x*y²/z; invariant torus rank 3.
sp={a:1,c:y,b:z/y**2,d:x*y**2/z}
Q=mat.applyfunc(lambda e:S.cancel(e.subs(sp,simultaneous=True)))
det=DomainMatrix.from_Matrix(Q).to_field().det().as_expr()
J=S.factor(det/(f**4*S.prod(numer)).subs(sp,simultaneous=True))
G=S.expand(S.cancel((1+x)*(1+y)*J*(1-x-z)*(1-x-x*y/z)))
assert all(t.as_powers_dict().get(v,0).is_Integer if isinstance(t.as_powers_dict().get(v,0),S.Basic) else True for t in S.Add.make_args(G) for v in (x,y,z)),G
mon=[(int(t.as_coeff_Mul()[0]),*map(int,[t.as_powers_dict().get(q,0) for q in (x,y,z)])) for t in S.Add.make_args(G)]
from pathlib import Path
from collections import defaultdict
from math import comb
from flint import fmpq as Q,fmpq_poly as Poly
import json,sys
op=[Poly(v) for v in json.loads(Path('recurrence.json').read_text())]
g=mon
terms=defaultdict(Q)
for c,r,s,w in g:
 e=w+2*r-2
 j0=max(0,e)-r
 for j in range(abs(e)+1):
  top=j-1
  parity=(top%2)-2*(top%2) # -1 for odd, zero if even
  shift=(top-parity)//2
  value=Q(c*comb(abs(e),j)*(-1 if (e>0 and (e-j)%2) else 1),2**abs(e))*Q(4)**j0
  terms[parity,shift,j0,s,w]+=value
x=Poly([0,1]);one=Poly([1]);start=4
def check(N):
 vals=[u(N) for u in op]
 for e in (-1,0):
  ab=Q(e,2)
  # Difference of adjacent W masses, shown on normalized W(0)=1.
  def A(q):return 4*(N+8-q)**2*(4*N+30-q)*(2*N+ab+15-q)
  def B(q):return (2*N-q)**2*q*(q+1)
  weights=[Q(1)]
  for q in range(1,85):weights.append(weights[-1]*A(q-1)/B(q))
  observations=[Q(0) for q in range(85)]
  for i in range(8):
   n=N+i
   for (p,t,d,s,w),c in terms.items():
    if not c or p!=e:continue
    choice=Q(1);k=0
    for q in range(start,85):
     while k<q+d:
      k+=1;choice*=Q(2*n+ab+t+1-k,k)
     numerator=comb(2*n-q,n)*comb(2*n-q-w,n)*comb(4*n,q-s)*4**q
     observations[q]+=c*choice*numerator*vals[i]
  obs=[v/weights[q] for q,v in enumerate(observations) if q>=start]
  # Independent direct interpolation of original summands rather than supplied falling-factorial matrix.
  coeff=Poly([]); b=one; dif=obs
  for j in range(79):
   coeff+=b*dif[0]
   dif=[v-u for u,v in zip(dif,dif[1:])]
   b=b*(x-(start+j))/(j+1)
  assert all(v==0 for v in dif)
  assert coeff(84)==obs[-1]
  # Reconstruct the full antiderivative in q and check it as polynomial.
  a=A(x);be=B(x); ant=Poly([]);left=coeff
  while left.degree()>=4:
   j=left.degree()-4
   c=left.leading_coefficient()/3
   ant+=c*x**j
   left-=c*(a*(x+1)**j-be*x**j)
  assert not left and a*ant(x+1)-be*ant==coeff,(N,e,left)
if __name__=='__main__':
 ns=list(map(int,sys.argv[1:])) or list(range(150,292))
 for j in ns:check(j)
 print(f'All {len(ns)} exact two-parity polynomial identities passed.')

