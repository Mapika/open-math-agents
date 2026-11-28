from math import gcd
from itertools import combinations
pts=[(9522,3191),(8835,5877),(7654,795),(8250,3515),(9864,3633),(4728,7954),(3480,5391),(7176,1153),(4182,3167),(2639,1456),(7295,8804),(6005,3140)]
def norm(v):
 a,b,c=v; g=gcd(gcd(a,b),c);sg=next(i for i in v if i)
 if sg<0:g=-g
 return a//g,b//g,c//g
def cross(u,v):
 x,y,z=u;X,Y,Z=v
 return norm((y*Z-Y*z,z*X-Z*x,x*Y-X*y))
P=[(x,y,1) for x,y in pts];J=[(a,b,cross(P[a],P[b])) for a,b in combinations(range(12),2)]
C=[{j for j,(a,b,l) in enumerate(J) if i in (a,b)} for i in range(12)]
for u,v in combinations(range(66),2):
 a,b,l=J[u];c,d,m=J[v]
 if len({a,b,c,d})==4:
  p=cross(l,m);assert p[2]
  P.append(p); C.append({u,v})
assert len(set(P))==len(P)==1497
carrier={l for a,b,l in J}; na=no=0
for i,A in enumerate(P):
 slopes={}
 for j in range(i):
  ell=cross(A,P[j]); hit=C[i]&C[j]
  assert bool(hit)==(ell in carrier)
  if hit:
   na+=1;assert ell==J[next(iter(hit))][2]
  else:
   no+=1;assert ell not in slopes
  slopes[ell]=j
print('points, common, outside',len(P),na,no)
