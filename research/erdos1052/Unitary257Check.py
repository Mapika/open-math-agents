from math import isqrt
facts = [(5,65537,[(65537,9)]),
         (6,769,[(769,11),(769,5),(11,3),(5,3)]),
         (7,7681,[(7681,167),(7681,23),(167,3),(23,3)]),
         (8,25601,[(25601,17),(17,9)]),
         (9,40961,[(40961,6827),(6827,3),(40961,3)]),
         (11,114689,[(114689,5),(5,3),(114689,3)]),
         (12,319489,[(319489,743),(319489,5),(743,3),(5,3)]),
         (14,163841,[(163841,47),(47,3),(163841,3)]),
         (16,786433,[(786433,35747),(35747,9)])]
for k,q,paths in facts:
 reachable={q};endpoints=set()
 assert pow(257,2**k,q)==q-1
 for a,b in paths:
  assert a in reachable and (a+1)%b==0
  if b in [3,9]: endpoints.add(a)
  else: reachable.add(b)
 for p in reachable:
  assert p not in [2,257] and all(p%i for i in range(2,isqrt(p)+1))
 assert any(b==9 for a,b in paths) or len(endpoints)>=2
print('Verified all nine finite obstructions.')
