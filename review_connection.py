"""Finite-field point audit on the exact factorial functionals and their derivatives."""
import math,sys
from fractions import Fraction
from flint import nmod_poly
import connection as c
# Spacing prevents carries from products before removing truncated u,v monomials.
P=17; W=2*P-1; L=W*P
def residue(a):
 return nmod_poly([int(a[i]) if i%W<P else 0 for i in range(min(len(a),L))],P)
def raw(a):
 return nmod_poly([a%P],P)
class E:
 def __init__(self,a,b=0,c=0): self.v=tuple(raw(x) if isinstance(x,int) else x for x in (a,b,c))
 def __add__(a,b):
  if not isinstance(b,E): b=E(b)
  return E(*(v+w for v,w in zip(a.v,b.v)))
 __radd__=__add__
 def __neg__(a): return E(*(-v for v in a.v))
 def __sub__(a,b): return a+(-b)
 def __rsub__(a,b): return b+(-a)
 def __mul__(a,b):
  if not isinstance(b,E): b=E(b)
  v,x,y=a.v; t,u,w=b.v
  return E(residue(v*t),residue(x*t+v*u),residue(y*t+v*w))
 __rmul__=__mul__
 def inv(a):
  # Freshman's dream. Removing u^P and v^P preserves the two formal derivations.
  v,x,y=a.v; d=pow(int(v[0]),-1,P); z=E(v)**(P-1)*d; h=residue(-z.v[0]*z.v[0])
  return E(z.v[0],residue(h*x),residue(h*y))
 def __truediv__(a,b): return a*(b if isinstance(b,E) else E(b)).inv()
 def __rtruediv__(a,b): return b*a.inv()
 def __pow__(a,n):
  if n==0: return E(1)
  if n==1: return a
  r=a**(n//2)
  return r*r*(a if n%2 else 1)
def moments(y):
 return tuple(sum(int(v[i])*math.factorial(i%W)*math.factorial(i//W) for i in range(len(v)) if i%W<P)%P for v in y.v)
u=E(nmod_poly([0,1],P));v=E(nmod_poly([0]*W+[1],P))
def run(Q,T,matrices,inp):
 q,s=E(Q,1,0),E(T,0,1)
 x=q*q;w=s/q; p=1/(w*w);m=x*u+v;a=m-x-1
 b=-x+u*x-u*x*x+v*x-v;cc=-x*m
 r=1/w
 gl=[rj*rj+(x+1)*rj+m*(x/rj-rj) for rj in (r,-r)]
 gs=-p+x*m*a/p+x*x*m*m/(p*p)
 gamma=[(x+1+2*rj)/(1+x/p) for rj in (r,-r)]
 z=1/(b-gs)
 states=[(1/(b-g)-z)/(m-y) for g,y in zip(gl,gamma)]+[z]
 ds=[rj*(rj+1)/(rj-1) for rj in (r,-r)]+[p,p*(x-p)/(x*(p+x))]+[rj*(rj+x)/(x*(rj-x)) for rj in (r,-r)]+[p/(x*x)]
 states.extend(1/(u-d) for d in ds);states.append(E(1))
 M=list(map(moments,states))
 def scalar(val):
  def ev(poly):
   return sum((int(k.numerator)*pow(int(k.denominator),-1,P))*pow(Q,i,P)*pow(T,j,P) for (i,j),k in poly.items())%P
  return ev(val.numer)*pow(ev(val.denom),-1,P)%P
 def rowval(row):return sum(scalar(cj)*m[0] for cj,m in zip(row,M))%P
 for axis,mat in enumerate(matrices,1):
  for i,row in enumerate(mat):assert M[i][axis]==rowval(row),(Q,T,axis,i,M[i],rowval(row))
 # Recover G_e of the literal ordered-list count from the cubic column recurrence.
 h=[E(1),m]
 h.append(a*h[1]+b+x)
 for k in range(3,7):h.append(a*h[-1]+b*h[-2]+cc*h[-3])
 d1=[1,-a*a-2*b,b*b-2*a*cc,-cc*cc];d2=[1,b,a*cc,-cc*cc];D=[sum(d1[i]*d2[k-i] for i in range(4) if 0<=k-i<4) for k in range(7)]
 t=w*w; den=sum(d*t**i for i,d in enumerate(D))
 for e in range(2):
  num=sum(t**k*sum(D[i]*h[k-i]*h[k-i+e] for i in range(k+1)) for k in range(6))
  assert moments(num/den)[0]==rowval(inp[e]),(Q,T,e,moments(num/den),rowval(inp[e]))
 return M
if __name__=='__main__':
 matrices=[c.connection(z) for z in (c.q,c.s)]; inp=[c.parity(e) for e in range(2)]
 count=0
 for Q,T in ((i,j) for i in range(2,10) for j in range(2,12)):
  try: run(Q,T,matrices,inp)
  except (ValueError,ZeroDivisionError):continue
  print('PASS',P,Q,T,flush=True);count+=1
 assert count>=3
