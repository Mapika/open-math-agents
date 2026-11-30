from flex import *
from math import floor,ceil,exp
from functools import lru_cache
from multiprocessing import Pool
UL=-1360000000
UR=525000
def guess(v):
 l,h=UL/1e9,UR/1e9
 for _ in range(40):
  u=(l+h)/2;r=exp(u)
  es=[exp(e*u) for e in E]
  mu=(sum(e*z for e,z in zip(E,es))-r-1/r)/(5+r-1/r-sum(es))
  if mu<v:l=u
  else:h=u
 return (l+h)/2
def rad(i):return A(i)/10**9
@lru_cache(maxsize=30000)
def at(i):
 u=rad(i);b=B(u);bm=B(u,-1)
 return pars(u)[0],b.log(),(b if i<=0 else min(b.lower(),bm.lower())).log()
def ex(k,y,j,u,b):
 return -(k+j)*b - ((k+1)*y+(1-j)*M)*u
def use(k,y,j):
 z=((k+1)*y+(1-j)*M)/(k+j) if j==0 else y
 il=floor(guess(lo(z))*1e9)-2
 ih=ceil(guess(hi(z))*1e9)+2
 if il<UL or ih>UR:return None
 l,h=rad(il),rad(ih)
 if not (at(il)[0]<z and at(ih)[0]>z):return None
 if ih>0 and not ((k+j).upper()*4*h.sinh()/B(h,-1)).exp()<1040:return None
 i=(il+ih)//2
 return ex(k,y,j,rad(i),at(i)[1]).lower()-abs((k+j)*(at(i)[0]-z)).upper()*max(rad(ih-i),rad(i-il))
def chk(k,y):
 weights=[use(k,y,j) for j in (0,1)]
 ws=[w for w in weights if w is not None]
 if not ws:return False
 p=max(ws)
 if not p>-7000:return False
 for j in [-1 if weights[0] is not None else 0,2 if weights[1] is not None else 1]:
  z=(((k+1)*y+(1-j)*M)/(k+j)).mid()
  i=round(guess(float(z))*1e9)
  i=max(10000,min(UR,i)) if j<=0 else min(-10000,max(UL,i))
  aub=ex(k,y,j,rad(i),at(i)[2]).upper()
  if not p-aub>32:return False
 return True
def recurse(kl,kh,yl,yh,depth=0):
 k=box(kl,kh);y=yl.union(yh)
 if chk(k,y):return 1
 if depth>16:raise ValueError((kl,kh,lo(yl),hi(yh)))
 if depth%2==0 and kh>kl:
  m=(kl+kh)//2
  return recurse(kl,m,yl,yh,depth+1)+recurse(m+1,kh,yl,yh,depth+1)
 ym=(yl+yh)/2
 return recurse(kl,kh,yl,ym,depth+1)+recurse(kl,kh,ym,yh,depth+1)
def line(kl):
 kh=min(kl+7,2000)
 yl=1156-A(D)/(kl+1);cnt=0
 while yl<1156:
  yh=min(A(1156),yl+100)
  cnt+=recurse(kl,kh,yl,yh)
  yl=yh
 return cnt
if __name__=='__main__':
 with Pool(8) as pool:
  print('Edge cells',sum(pool.imap_unordered(line,range(700,2001,8))))
