from fractions import Fraction
from math import gcd,prod
from collections import defaultdict
M=5000
prime=set(range(2,M+1))
for p in range(2,71):
 if p in prime: prime.difference_update(range(p*p,M+1,p))
families=0; computed=0; multiple=0; intersections=0
seen=defaultdict(set)
for d in range(11,601):
 ps=[p for p in sorted(prime) if p<=d and d%p==0]
 if min(ps)<11 or prod(ps)!=d: continue
 for n in range(d,M+1,d):
  m=n//d
  ks=[k for k in range((d+7)//8,d//2+1) if gcd(k,d)==gcd(k*m+1,d)==1]
  main=Fraction(3*d,8)*prod(Fraction(p-(1 if m%p==0 else 2),p) for p in ps)
  assert abs(len(ks)-main)<=3**len(ps)
  families+=1; multiple+=len(ps)>=2; intersections+=gcd(d,m)>1
  for k in ks:
   T=2*k*m+2
   assert T not in seen[n]
   seen[n].add(T)
   for q in range(1+(k*m)%d,T//2,d):
    if q in prime and T-q in prime:
     p=T-q
     assert q<p<=n and (p-1)**2%n==(q-1)**2%n
     computed+=1
print(families, multiple, intersections, sum(map(len,seen.values())),computed)
