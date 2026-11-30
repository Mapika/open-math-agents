from local import *
from functools import lru_cache
K=950
KMAX=2050
SQ=(2*A.pi()).sqrt()
Q=A('5.15').union(A('5.17'))
def qpref(u,h):
 r=u.exp();p=Q*r
 assert p>1
 neg=((1+2/(p-1))**2/(1+r)).upper()
 der=2*(1+1/(p-1))*(1+(1+1/(p-1))*h)*(1+r*h/(1+r))+r/(1+r)*(1+(1+1/(p-1))*h)**2
 return neg,der.upper(),((1+2/(p-1))**2).upper()
def sbound(t):
 # Trade enclosure for a sign bound when argument is tiny.
 a=abs(t).upper()
 if a < A('.4'): return A(0, (a**3/6).upper())
 return t.sin()-t
def log_remainder(w):
 # Enclose log(1+w)-w for |w|<1.
 mag=abs(w).upper()
 assert mag<A('.8')
 acc=C(0)
 for j in reversed(range(2,13)):
  acc=(-1)**(j+1)*A(1)/j+w*acc
 rem=mag**13/(13*(1-mag))
 return w*w*acc+C(A(0,rem.upper()),A(0,rem.upper()))
def central(u,k):
 mu,V=pars(u); b=B(u); r=u.exp(); sinhu=r-1/r; coshu=r+1/r
 core=A('4')
 h=(core/(k.lower()*V.lower()).sqrt()).upper()
 neg,der,full=qpref(u,h)
 total=A(0); es=[(e*u).exp() for e in E]
 for i in range(100):
  v=box(core*i/100,core*(i+1)/100)
  t=v/(k*V).sqrt()
  re=(-2*sinhu*((t/2).sin()*(t/2).sin())+sum(2*y*((e*t/2).sin()*(e*t/2).sin()) for e,y in zip(E,es)))/b
  im=(coshu*t.sin()-sum(y*(e*t).sin() for e,y in zip(E,es)))/b
  # The imaginary linear term equals -mu*t. Stable cancellation in the small sine differences.
  ic=(coshu*sbound(t)-sum(y*sbound(e*t) for e,y in zip(E,es)))/b
  w=C(re,im)
  g=-k*(C(re,ic)+log_remainder(w))
  em1=C(-2*((t/2).sin()*(t/2).sin()),t.sin())
  p=Q*r
  nor=(1+p/(p-1)*em1)**2*(1+r/(1+r)*em1)
  ri=(g.exp()*nor).real
  total+=ri.lower()*core/100
 return (total*2/SQ).lower()
@lru_cache(maxsize=1)
def arcs():
 cuts=[(0,.01,.000002),(.01,.06,.000012),(.06,.17,.00012),(.17,.5,.00032),(.5,1.58,.001)]
 raw=[]
 for aa,bb,step in cuts:
  aa,bb,step=map(lambda x:A(str(x)),(aa,bb,step))
  for t in grid(aa,bb,step):
   raw.append((t.lower(),t.upper(),t.upper()-t.lower(),max(A(0),(1-t.cos()).lower()),[max(A(0), (1-(e*t).cos()).lower()) for e in E]))
 return raw
def absarcs(u,k):
 mu,V=pars(u);b=B(u);r=u.exp()
 h=(A(4)/(k.upper()*V.upper()).sqrt()).lower()
 neg,der,full=qpref(u,A('.2'))
 ds=[(e*u).exp() for e in E]
 s=[]
 kmin=int(float(k.lower()))-1
 assert 0<kmin and k>kmin
 for eta in [1,-1]:
  be=B(u,eta)
  if eta==-1 and u< A('-.025'):
   # relative to b_+, absolute suppression over the negative half-circle
   assert u<0
   s.append((full*A.pi()*(k.upper()*V.upper()).sqrt()/SQ*((b/(b+(1/r-r)*A('.99'))).upper()**(kmin))).upper())
   continue
  odd=-eta*(r-1/r)
  weights=[lower(z/be) for z in ds];od=lower(odd/be)
  if od<0:
   weights[0]+=od
   assert weights[0]>0
   od=A(0)
  lin1=lower((sum(e*(e*u).exp() for e in E)-r-1/r)/be)
  lin3=upper(sum(e**3*(e*u).exp() for e in E)/(6*be))
  sm=A(0)
  for tl,tr,dt,def1,dv in arcs():
   if eta==1 and tr<h:continue
   den=max(A(1),(1+od*def1+sum(w*d for w,d in zip(weights,dv))).lower())
   if tr<A('.2'):
    tang=(lin1-lin3*tr**2)*tl
    if tang>0:den=(den**2+tang**2).sqrt()
   width=dt if eta==-1 else min(dt,(tr-h).upper())
   mult=(min(full,1+der*tr) if tr<A('.2') else full) if eta==1 else min(full,neg*((r-1)**2+r*tr**2).sqrt())
   sm+=width*mult*den**(-(kmin))
  s.append((2*(k.upper()*V.upper()).sqrt()/SQ*sm).upper())
 return s
if __name__=='__main__':
 for x in [-1.22,-1.0,-.8,-.4,-.1,-.05,-.03,-.02,-.015,-.012,-.01,-.009,-.008,-.007,-.006,-.005,-.004,-.003,0,.00047,.00050]:
  u=box(A(str(x)),A(str(x))+A('1e-8'))
  k=box(950,1001)
  a=central(u,k)
  b,c=absarcs(u,k)
  print(x,'lb',lo(a-b),'center',lo(a),'tail',hi(b),'neg',hi(c),flush=True)
