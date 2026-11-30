from flint import arb as A, acb as C, ctx
from math import ceil
ctx.prec=96
E=(2,4,22,1130)
M=6852224
D=M+1156
K=2000
KMAX=10100
Q=A(5).union(A('5.17'))
def B(u,sign=1,j=0):
 return (5 if not j else 0)+sign*(u.exp()-(-1)**j*(-u).exp())-sum(e**j*(e*u).exp() for e in E)
def pars(u):
 b=B(u); mu=-B(u,1,1)/b
 return mu,mu**2-B(u,1,2)/b
def box(a,b): return A(a).union(A(b))
def sub(a,b,N):
 return [box(a+(b-a)*i/N,a+(b-a)*(i+1)/N) for i in range(N)]
def grid(a,b,h):
 return sub(a,b,ceil(float((b-a)/h))+1)
def lower(x):return x.lower()
def upper(x):return x.upper()
def hi(x):return float(x.upper())
def lo(x):return float(x.lower())
def coef_r8(u):
 return int(round(hi(u)*1e9))
SQ=(2*A.pi()).sqrt()
def arc_cells():
 cuts=[(0,.012,.000003),(.012,.06,.000015),(.06,.15,.0001),(.15,1.58,.001)]
 raw=[]
 for aa,bb,step in cuts:
  aa,bb,step=map(lambda x:A(str(x)),(aa,bb,step))
  for t in grid(aa,bb,step):
   raw.append((t.lower(),t.upper(),t.upper()-t.lower(),[max(A(0), (1-(e*t).cos()).lower()) for e in E]))
 return raw
def local(u,arcs):
 # Return lower positive contribution and negative absolute / relative height.
 mu,V=pars(u); b=B(u); r=u.exp(); p=Q*r
 umax=abs(r-1).upper()
 assert (p-1)**2*(1+r)>30 and (p-1)**2*(1+r)<36
 negpref=((1+2/(p-1))**2/(1+r)).upper()
 assert ((1+2/(p-1))**2).upper()<2.3
 prefder=A(4)
 assert 2*(1+1/(p-1))*(1+(1+1/(p-1))*.001)*(1+r*.001/(1+r)) + r/(1+r)*(1+(1+1/(p-1))*.001)**2 <prefder
 assert V>0 and V<10**8 and b>A('.3')
 # Core and tail share a fixed radius h. All standardized |v|<=3.5 fit into h.
 core=A('3.5')
 h=(core/(K*V.lower()).sqrt()).upper()*A('1.01')
 assert h<A('.001')
 zs=C(u,A(0,h))
 v1,v2,v3=[B(zs,1,j)/B(zs) for j in (1,2,3)]
 third=abs(v3-3*v1*v2+2*v1**3).upper()/(V.lower()*V.lower().sqrt())
 # Integral over core, integrating the real part via the Taylor remainder.
 central=A(0)
 for i in range(70):
  v=box(core*i/70,core*(i+1)/70)
  err=third*v.upper()**3/(6*A(K).sqrt())
  # cos(real angle) can always be bounded below by -1; handle sign.
  cs=err.cos().lower() if err<A.pi() else A(-1)
  rc=cs*((-err).exp() if cs>0 else err.exp())
  center=(rc-err.exp()*prefder*v.upper()/(K*V.lower()).sqrt())*(-v**2/2).exp()
  central+=center.lower()*core/70
 central=central*2/SQ
 # Gaussian and large-arc tails for each sign. Re-part deficits include
 # the contribution from e=2 which absorbs the negative odd term on this half circle.
 side=[]
 for eta in [1,-1]:
  be=B(u,eta)
  assert be>A('.3')
  w=sum(e**2*(e*u).exp()*(1-(e*h)**2/12) for e in E)-abs(r-1/r)
  ell=sum(e*(e*u).exp()*(1-(e*h)**2/6) for e in E)-(r+1/r)
  assert w>0 and ell>0
  Z=w/be+(ell/be)**2
  c=(Z/(2*V*(1+Z*h*h))).lower()
  assert c>0
  if eta==1:
   tail=(1+prefder*h)*(-c*core**2).exp()/(c*core*SQ)
  else:
   tail=negpref*(umax/(2*c).sqrt()+r/(c*SQ*(K*V).sqrt()))
  deltas=[(e*u).exp() for e in E]
  deltas[0]-=abs(r-1/r)
  weights=[lower(z/be) for z in deltas]
  assert min(weights)>0
  sm=A(0)
  lin1=lower((sum(e*(e*u).exp() for e in E)-r-1/r)/be)
  lin3=upper(sum(e**3*(e*u).exp() for e in E)/(6*be))
  for tl,tr,dt,deficits in arcs:
   if tr<h:continue
   # the integrating arc goes only to pi/2. For the final clipped interval,
   # estimates below also hold slightly further, up to 1.58 (less than 2pi/3).
   den=1+sum(w*d for w,d in zip(weights,deficits))
   if tr<A('.001'):
    tang=(lin1-lin3*tr**2)*tl
    if tang>0: den=(den**2+tang**2).sqrt()
   width=min(dt,(tr-h).upper())
   mult=A('2.3') if eta==1 else negpref*(umax+r*tr)
   sm+=width*mult*den**(-K)
  tail+=2*(KMAX*V.upper()).sqrt()/SQ*sm
  side.append(tail.upper())
 return central.lower()-side[0],side[1]
if __name__=='__main__':
 arcs=arc_cells()
 for u in grid(A('-.003'),A('.0004'),A('.000004'))[::10]:
  a,b=local(u,arcs)
  print(hi(u),round(lo(a),4),round(hi(b),7),flush=True)
