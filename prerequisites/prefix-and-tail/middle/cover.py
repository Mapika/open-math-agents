from local import *
from math import exp, log, floor
import sys
ulo=A('-.003')
uhi=A('.0004')
def guess(v):
 l,h=-.003,.0004
 for _ in range(34):
  u=(l+h)/2
  r=exp(u)
  b=5+r-1/r-sum(exp(e*u) for e in E)
  mu=(sum(e*exp(e*u) for e in E)-r-1/r)/b
  if mu<v:l=u
  else:h=u
 return (l+h)/2
from functools import lru_cache
def exact_u(i):return A(i)/10**9
@lru_cache(maxsize=30000)
def at(i):
 u=exact_u(i)
 return pars(u)[0],B(u).log(),min(B(u).lower(),B(u,-1).lower()).log()
def enclose(target):
 i=floor(guess(lo(target))*1e9)-2
 j=ceil(guess(hi(target))*1e9)+2
 if i < -3000000 or j>400000:return None
 l,h=exact_u(i),exact_u(j)
 if not (at(i)[0]<target and at(j)[0]>target):return None
 return i,j
def ex(k,f,j,u,b):
 return -(k+j)*(b+1156*u) - (f-j)*D*u
def bounds(k,f,j):
 subk=k+j
 z=1156+(f-j)*D/subk
 rng=enclose(z)
 if not rng:return None
 il,ih=rng; L,R=exact_u(il),exact_u(ih)
 H=1 if R<=0 else (subk.upper()*4*R.sinh()/B(R,-1)).exp().upper()
 if H>1350:return None
 # Convexity of -log b - u*s/k at its minimizer.
 # The tangent at any contour, in particular the middle bracket, is a lower bound.
 mid=(il+ih)//2
 u=exact_u(mid)
 slope=subk*(at(mid)[0]-z)
 val=ex(k,f,j,u,at(mid)[1])
 penalty=abs(slope).upper()*max(abs(R-u).upper(),abs(L-u).upper())
 return val.lower()-penalty
def run():
 low=K
 # 69 billion is covered by the preceding theorem.
 high=10070
 best=1e20;cnt=0
 for a in range(low,high+1,20):
  k=box(a,min(a+19,high))
  for fi in range(400):
   f=box(A(fi)/400,A(fi+1)/400)
   weights=[bounds(k,f,j) for j in (0,1)]
   if all(w is None for w in weights): raise AssertionError(('missing',a,fi))
   ref=max(w for w in weights if w is not None)
   assert ref > -3900
   for j in [-1 if weights[0] is not None else 0,2 if weights[1] is not None else 1]:
    # The absolute integral is at most 100 exp(exponent); geometric outward sum <2.
    if j<=0:
     # approximation to its positive saddle, restricted to short-pole-safe annulus
     v=1156+((f-j)*D/(k+j)).mid()
     i=max(10000,min(400000,round(guess(float(v))*1e9)))
    else:
     v=1156+((f-j)*D/(k+j)).mid()
     i=min(-10000,max(-3000000,round(guess(float(v))*1e9)))
    u=exact_u(i); aub=ex(k,f,j,u,at(i)[2]).upper()
    gap=ref-aub
    if not gap>21:raise AssertionError(('gap',a,fi,j,lo(gap),ref,aub))
    best=min(best,lo(gap))
   cnt+=1
 print('boxes',cnt,'minimum log gap',best)
if __name__=='__main__':run()
