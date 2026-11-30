"""Rigorous compact-phase pole bound for N <= n <= 5.5 N, Arb balls throughout."""
from flint import arb, acb, ctx
from math import factorial
from pathlib import Path
ctx.prec=186
A=arb; C=acb
import sys
half=(sys.argv[1:] == ['lower'])
assert half or sys.argv[1:]==['upper']
N=(5*10**11 if half else 10**12);M=6852224;K=(27 if half else 16);E=(2,4,22,1130)
pi=A.pi()
# The two rational endpoints have opposite signs for both the short and full root.
qlo=A(51549409133932405908)/10**19;qhi=A(51549409133932405909)/10**19
def poly(q):return q-5-1/q+sum(q**(-e) for e in E)
assert poly(qlo)+qlo**(-M)<0<poly(qhi)
q=qlo.union(qhi);delta=2*(q-1)**2/(M+1156)
rows=[]
for eta in (1,-1):
 for k in range(1,K+1):
  tau=C(0,2*k*pi)
  def P(v):return 5+eta*(v.exp()-(-v).exp())-sum((e*v).exp() for e in E)
  v=tau/M
  for _ in range(14):v=((tau+P(v).log())/M).mid()
  err=((tau+P(v).log())/M-v).abs_upper()/(1-A(1500)/M)
  v=C(v.real+A(0,err),v.imag+A(0,err))
  assert v.real>0 and v.real<A(3)/10**10
  z=eta*v.exp();p=(M*v).exp()
  deriv=eta*(v.exp()+(-v).exp())-sum(e*(e*v).exp() for e in E)
  a=(1+1/z)*(q-1/z)**2/(z*(M*p-deriv)*delta)
  if eta==1 and k==1:omega=v.imag
  u=N*(v-C(0,k*omega))
  rows.append((eta,k,u,a))
# Taylor bound on a rectangular box: expand jointly in the two coordinates,
# then bound the analytic remainder before evaluating any inequality on balls.
def run():
 d,nx,nt,span=(10,320,80,A(1)) if half else (6,112,100,A(9)/2)
 threshold=A(1)/(10**14 if half else 10**8)
 terms=[(i,j) for i in range(d+1) for j in range(d+1-i)]
 hx=pi/nx; ht=span/(2*nt)
 coeff=[]
 for eta,k,u,a in rows:
  freq=C(0,-k)*hx;vel=-u*ht
  D=[freq**i*vel**j/(factorial(i)*factorial(j)) for i,j in terms]
  z=freq.abs_upper()+vel.abs_upper()
  rem=z.exp()*z**(d+1)/factorial(d+1)
  coeff.append((eta,k,u,a,D,rem))
 angles=[[C(0,-k*(2*i+1)*hx).exp() for k in range(K+1)] for i in range(nx)]
 lowest=1
 for b in range(nt):
  t0=1+(2*b+1)*ht
  ct=[a*(-u*t0).exp() for eta,k,u,a,D,rem in coeff]
  remainder=2*sum(v.abs_upper()*row[-1] for v,row in zip(ct,coeff))
  for i in range(nx):
   v=[2*x*angles[i][row[1]] for x,row in zip(ct,coeff)]
   # Sum each Taylor coefficient before taking its absolute value.
   for parity in (1,-1):
    w=[(x if eta==1 else parity*x) for x,(eta,k,u,a,D,rem) in zip(v,coeff)]
    center=1+sum(x.real for x in w)
    lower=center-remainder
    for z in range(1,len(terms)):
     lower-=sum((x*row[-2][z]).real for x,row in zip(w,coeff)).abs_upper()
    if not lower>threshold:
     print('unchecked',b,i,parity,'lower',lower,'center',center,'rem',remainder,flush=True)
     return False
    lowest=min(lowest,float(lower.lower()))
  if b%10==0:print(b,lowest,flush=True)
 print('All boxes pass, lower bound',lowest)
 return True
if __name__=='__main__':assert run()
