"""Verify the symbolic quadratic-trace exclusion at index eight (requires SymPy)."""
from math import gcd, isqrt, lcm
from sympy import QQ
from sympy.polys.fields import field
from sympy.polys.rings import ring
K,u=field('u',QQ); R,y=ring('y',QQ)
D=[R(2),y]
def part(f):
 p,_=f.numer.div(f.denom)
 poly=R(p.get((0,),0)); lift=K(p.get((0,),0))
 for (k,),c in p.items():
  if not k:continue
  while len(D)<=k:D.append(y*D[-1]-D[-2])
  poly+=c*D[k];lift+=c*(u**k+u**-k)
 diff=f-lift
 s=0 if not diff else (1 if diff.numer.LC*diff.denom.LC>0 else -1)
 return poly,lift,s

def reciprocal(poly):
 return sum((c*u**(-k) for (k,),c in poly.items()),K(0))

def sign_from(poly):
 # After substituting u=B+z, all coefficients nonnegative or nonpositive.
 # Then the polynomial has the sign of its leading coefficient for u>B.
 if not poly:return 0
 B=1
 var=poly.ring.gens[0]
 while True:
  z=poly.compose(var,var+B)
  if all(c*z.LC>0 for c in z.values()):return B
  B*=2

def threshold(f):
 assert f
 return max(sign_from(f.numer),sign_from(f.denom))

def certify(N):
 bound=2; nodes=[((u-1)/2,1,2)]
 for level in range(1,N+1):
  children=[]
  if level==N:
   for f,_,_ in nodes:
    V=f+1
    vv=(reciprocal(V.numer)/reciprocal(V.denom))*V-1
    assert vv
    bound=max(bound,threshold(vv))
   print('final',level,'cells',len(nodes),'U bound',bound,flush=True)
   return bound
  for f,start,step in nodes:
   p,lift,sign=part(f)
   cp=p.compose(y,start+step*y)
   mod=lcm(*(c.denominator for (j,),c in cp.items() if j))
   for a in range(mod):
    value=cp(a);frac=QQ(value.numerator % value.denominator,value.denominator)
    digit=lift-frac-int(frac==0 and sign<0)
    lo=f-digit
    hi=digit+1-f
    assert lo.numer.LC*lo.denom.LC>0 and hi.numer.LC*hi.denom.LC>0
    bound=max(bound,threshold(lo),threshold(hi))
    children.append((digit/lo,start+a*step,step*mod))
  nodes=children
  print('digits',level,'cells',len(nodes),'U bound',bound,flush=True)
def finite(Y,N):
 # The positive root of A z²+B z+C is the current complete quotient.
 A,B,C=4,4-2*Y,2-Y
 for j in range(1,N+1):
  assert A>0 and C<0
  disc=B*B-4*A*C
  assert isqrt(disc)**2!=disc
  w=(isqrt(disc)-B)//(2*A)
  assert w>0
  if j==N:
   return not (B==C==-w*A)
  A,B,C=-(A*w*w+B*w+C),-(2*A*w+B)*w,-A*w*w
  h=gcd(A,gcd(B,C))
  A//=h;B//=h;C//=h

if __name__=='__main__':
 B=certify(8)
 # U=Y-1/U>Y-1, so Y>=B+1 already lies beyond the proved threshold.
 samples=range(5,B+1,2)
 exceptions=[Y for Y in samples if not finite(Y,8)]
 assert exceptions==[7]
 print('finite odd traces',len(samples),'unique fixed exception',exceptions)
