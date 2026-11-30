"""Certify all constants with outward dyadic intervals and write Q96 seed/weights."""
from pathlib import Path
from decimal import Decimal as D, localcontext
from fractions import Fraction
B=1<<3200
S=1<<96
E=(2,4,22,1130)
def ceilq(x,d): return -((-x)//d)
def pt(k):return (k*B,k*B)
def add(a,b):return (a[0]+b[0],a[1]+b[1])
def neg(a):return (-a[1],-a[0])
def mul(a,b):
 vals=[i*j for i in a for j in b]
 return (min(vals)//B,ceilq(max(vals),B))
def inv(a):
 assert a[0]>0
 return B*B//a[1],ceilq(B*B,a[0])
def power(a,n):
 if n==0:return pt(1)
 b=power(mul(a,a),n//2)
 return mul(a,b) if n%2 else b
def frac(x,y):return x*B//y,ceilq(x*B,y)
def residual(q):
 z=inv(q); out=add(q,add(pt(-5),neg(z)))
 for e in E:out=add(out,power(z,e))
 return out
def make_q():
 # Decimal supplies only a guess. Two signed dyadic evaluations certify it.
 with localcontext() as c:
  c.prec=990;q=D('5.15')
  for _ in range(12):q-=(q-5-1/q+sum(q**-e for e in E))/(1+q**-2-sum(e*q**(-e-1) for e in E))
  m=int(q*B)
 a,b=m-16384,m+16384
 assert residual((a,a))[1]<0<residual((b,b))[0]
 return a,b
q=make_q();z=inv(q);r=frac(1000605424862,10**12)
margin=add(pt(5),add(neg(r),inv(r)))
for e in E:margin=add(margin,neg(power(r,e)))
assert margin[0]*10000>B
def rounded(v):
 k=(v[0]*S+B//2)//B
 assert max(abs(v[0]*S-k*B),abs(v[1]*S-k*B)) < B
 return k
d={0:1,1:-5,2:-1,**{e+1:1 for e in E}}
R=[pt(0)]*1132
for j in range(1131,0,-1): R[j-1]=mul(add(R[j],pt(-d.get(j,0))),z)
assert R[0][0]<=B<=R[0][1]
seed=[]; weights=[];b=[];rn=pt(1)
for n in range(1132):
 x=(6 if n==0 else 1 if n==1 else -1 if n in E else 0)-sum(c*b[n-k] for k,c in d.items() if 0<k<=n)
 b.append(x)
 if n>0:
  seed.append(rounded(mul(rn,add(pt(b[n]),neg(mul(q,pt(b[n-1])))))))
  rn=mul(rn,r)
  if n<=1130:
   v=neg(mul(rn,R[n]));assert max(map(abs,v))<B
   weights.append(rounded(v))
assert all(abs(x)<=S for x in seed)
# Rows stored as signed decimal, read with GMP-independent integer parsing.
rows=[str(rounded(q)),str(rounded(inv(r))),*(str(x) for x in seed),*(str(x) for x in weights)]
Path('q96.txt').write_text('\n'.join(rows)+'\n')
# The payoff from the norm bound may be checked with integer comparisons only.
# floor-real ratio exceeds 5.15 by the physical ratio after a short prefix.
assert 200*b[11]-50>1030*b[10]
assert 103**1000 > 20**1000*11**683 # log_11(5.15)>0.683
print('certified',len(seed),'seeds and',len(weights),'weights;',sum(bool(x) for x in weights),'nonzero')
