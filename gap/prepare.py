from flint import arb as A,ctx
from math import *
from pathlib import Path
import struct,sys
D=Path(__file__).parent
ctx.prec=128
def exact(x):
    v=float(x.mid())
    assert abs(x-A(v)) < A(2)**-47
    return v
def setup():
    pi=A.pi()
    with (D/'roots.bin').open('wb') as o:
        for B in (1<<14,1<<28):
            for i in range(1<<14):
                a=A(2)*pi*i/B; co,si=a.cos(),a.sin()
                v,w=map(exact,(co,si))
                assert abs(co-A(v))<A(2)**-52 and abs(si-A(w))<A(2)**-52
                o.write(struct.pack('dd',v,w))
def values(i):
 u=A(i)/10**12
 r=u.exp(); odd=r-1/r;add=r+1/r;f=[(e*u).exp() for e in (2,4,22,1130)]
 return r,odd,add,*f,5-abs(odd)-sum(f)
def check_gamma():
 qd=A(float.fromhex("0x1.49ea8d4af5868p+2"))
 def poly(x):return x-5-1/x+sum(x**-e for e in (2,4,22,1130))
 assert poly(qd-A(2)**-48)<0 and poly(qd+A(2)**-48)>0
 # The short-pole comparison gives 0 < q - gamma < 2 * 5^(-6852224).
 assert 2*A(5)**-6852224<A(2)**-110
def prep(src,dst):
 check_gamma()
 with open(src) as f,open(dst,'wb') as o:
  for line in f:
   k,s,j,ii,N,il,ir=map(int,line.split())
   assert 11<=k<=701 and 0<=s<=j<6852224 and il<ii<ir and il>=-1600000000000 and ir<610000000
   assert N>j-s and N&(N-1)==0 and 512<=N<=2**27
   P=values(ii); b=P[-1];assert b>A(2)**-13
   for z,lo in ((ir,s+N),(il,j-N)):
    v=values(z)[-1];assert v>0
    d=A(z-ii)/10**12
    bound=150*(k*(b/v).log()-d*lo).exp()/(1-(-abs(d)*N).exp())
    assert bound < A('1e-22')
   # Concavity of b certifies the annulus between these circles and radius .9.
   o.write(struct.pack('iiiiq8d',k,s,j,N,ii,*map(exact,P)))
if __name__=='__main__':
 if sys.argv[1]=='roots':setup()
 else:prep(*sys.argv[1:])
