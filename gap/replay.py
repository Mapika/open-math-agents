"""Directed Arb DFT for tiles for which the binary64 forward bound is insufficient."""
from flint import arb as A,acb as C,ctx
from math import *
from pathlib import Path
from multiprocessing import Pool
import re,sys
D=Path(__file__).parent
def check(row):
 k,l,h,ii,N,il,ir=row
 ctx.prec=120
 u=A(ii)/10**12;r=u.exp();q0,q1=A('5.15'),A('5.17')
 for _ in range(103):
  m=(q0+q1)/2
  f=m-5-1/m+sum(m**-e for e in (2,4,22,1130))
  if f>0:q1=m
  else:assert f<0;q0=m
 q=q0.union(q1)+A(0,A(2)**-110)
 es=[(e*u).exp() for e in (2,4,22,1130)]
 b=5-abs(r-1/r)-sum(es)
 omega=(2*A.pi()/N* C(0,1)).exp()
 points=[C(1)]*N
 for j in range(1,N):
  if j%1024==0:points[j]=(C(0,(2*A.pi()*j)/N)).exp()
  else:points[j]=points[j-1]*omega
 vec=[]
 for j,w in enumerate(points):
  bb=5+C((r-1/r)*w.real,(r+1/r)*w.imag)-sum(v*points[(j*e)%N] for e,v in zip((2,4,22,1130),es))
  vec.append((1-q*r*w)**2*(1+r*w)*(b/bb)**k)
 out=C.dft(vec)
 mn=min((out[i%N].real/N).lower() for i in range(l,h+1))
 assert mn>A('2e-21'),(row,mn)
 return k,l,h,float(mn)
if __name__=='__main__':
 tiles=[tuple(map(int,l.split())) for l in (D/'all.tiles').read_text().splitlines()]
 missing=set()
 for log,start,end in [('run-a.log',11,355),('run-b.log',356,701)]:
  lines=(D/log).read_text().splitlines()
  scanned=0
  rejected=0
  k=start
  by_k={i:[t for t in tiles if t[0]==i] for i in range(start,end+1)}
  for line in lines:
   if line.startswith('FAIL '):
    m=re.match(r'FAIL k=(\d+) s=(\d+)\.\.(\d+) tilt=(-?\d+) N=(\d+) ',line)
    k0,l,h,u,N=map(int,m.groups())
    assert k0==k and (k,l) not in missing and any(t[:5]==(k,l,h,u,N) for t in by_k[k])
    missing.add((k,l));rejected+=1
   else:
    m=re.fullmatch(r'(LAST )?k=(\d+) tiles=(\d+) worst=\S+ min=\S+ failed=(\d+)',line)
    assert m and bool(m.group(1))==(k==end)
    k0,c,f=map(int,m.groups()[1:])
    group=by_k[k]
    assert group[0][1]==0 and group[-1][2]==6852223
    assert all(t[2]+1==v[1] for t,v in zip(group,group[1:]))
    scanned+=len(group)
    assert (k0,c,f)==(k,scanned,rejected)
    k+=1
  assert k==end+1
 rows=[t for t in tiles if t[:2] in missing];assert len(rows)==len(missing)
 with Pool(10) as pool:
  for row in pool.imap_unordered(check,rows):print(*row,flush=True)
