from fractions import Fraction as F
from functools import lru_cache
import sys
@lru_cache(None)
def H(n):
 return sum((F(1,k) for k in range(1,n+1)),F(0))
def cmp(a,b,d):
 # All Euler midpoint remainders are between zero and 1/(6a²).
 p=(2*a+1)*(2*d+1)
 q=(2*b+1)**2
 if abs(p-q)*a*a>max(p,q):return p>q
 assert d<12000,(a,b,d)
 return H(d)+H(a)>2*H(b)
def endpoints(c,precision):
 a=c+1;b=a
 while H(b)-H(a)<=1:b+=1
 raw=[a,b]
 while a.bit_length()<precision+16:
  pivot=max(b+1,((2*b+1)**2//(2*a+1))//2)
  lo=pivot-1;hi=pivot+1
  while cmp(a,b,lo):lo-=1
  while not cmp(a,b,hi):hi+=1
  while lo+1<hi:
   mid=(lo+hi)//2
   if cmp(a,b,mid):hi=mid
   else:lo=mid
  a,b=b,hi;raw.append(b)
 return a,b,raw
if __name__=='__main__':
 for c in (5,6,7):
  a,b,raw=endpoints(c,4320)
  open(f'ratio-{c}.txt','w').write(f'{a} {b}\n')
  print(c,len(raw),raw[:4])
