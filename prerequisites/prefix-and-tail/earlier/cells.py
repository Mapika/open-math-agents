from flex import *
from multiprocessing import Pool
import sys
BINS=[700,780,870,970,1080,1200,1330,1470,1630,1800,2002]
def verify(task):
 il,ih,kl,kh,lvl=task
 u=box(A(il)/10**9,A(ih)/10**9);k=box(kl,kh)
 try:
  mu,V=pars(u);b=B(u)
  assert V>0 and V<5*10**8 and b>A('.09') and B(u,-1)>A('.09')
  assert (Q*u.exp()-1)**2*(1+u.exp())>A('.05')
  if il>=0 and (k.lower()*4*u.lower().sinh()/B(u.lower(),-1)).exp()>1040: return True,1
  c=central(u,k)
  t,neg=absarcs(u,k)
  p=(c-t).lower()
  assert neg.is_finite()
  if il>=0:
   ok=p-1040*neg>A('.04')
  else:
   ok=p-neg>A('.06')
 except (AssertionError,ValueError):ok=False;p=A('-100');neg=A(10)
 if ok: return True,1
 if lvl<5:
  m=(il+ih)//2
  x=verify((il,m,kl,kh,lvl+1))
  if not x[0]:return x
  y=verify((m,ih,kl,kh,lvl+1))
  if not y[0]:return y
  return True,x[1]+y[1]
 return False,(il,ih,kl,kh,hi(p),hi(neg))
def params():
 for a,b,du in [(-1360000000,-100000000,10000000),(-100000000,-15000000,2000000),(-15000000,-3000000,150000),(-3000000,0,50000),(0,525000,3500)]:
  for i in range(a,b,du):
   for j in range(len(BINS)-1):yield i,min(i+du,b),BINS[j],BINS[j+1],0
if __name__=='__main__':
 # Angular cells are read-only and can be shared by all subprocesses after fork.
 arcs();cnt=0
 with Pool(18) as pool:
  for ok,rv in pool.imap_unordered(verify,params(),chunksize=2):
   if not ok:
    raise AssertionError(rv)
   else:cnt+=rv
 print('certified subboxes',cnt)
 assert B(-A('5.15').log())>A('5.15')**(-M)
 assert 5+2*A('1.36').exp()+sum((e*A('.000525')).exp() for e in E)<25
 assert (1+Q*A('.000525').exp())**2*(1+A('.000525').exp())<100
 assert 25*(-M*A('.00001')).exp()<A('.5') and (-M*A('.00001')).exp()/A('.09')<A('.5')
 margin=A('.04')*A('.05')/(2*A.pi()*2002*5*10**8).sqrt()-400*A(-32).exp()
 assert margin>0 and margin.log()-7000>A(10**7).log()-4800000000*A('1.000605424862').log()
 assert 700<=(4800000000+M+4)//D and (13700000000+M+4)//D<=2000
