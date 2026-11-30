"""Direct interval quadrature at a destructive even exponent near the height cutoff."""
from flint import arb as A, acb as C, ctx
ctx.prec = 176
E=(2,4,22,1130)
k=701
s=6853106
n=(k-1)*6852224+s-4
assert s%2==0 and (n+6852224+4)//6853380==k

def args(u):
    r=u.exp()
    coeff=[(e*u).exp() for e in E]
    b=5+r-1/r-sum(coeff)
    mu=(sum(e*w for e,w in zip(E,coeff))-r-1/r)/b
    v=mu**2+(sum(e*e*w for e,w in zip(E,coeff))-r+1/r)/b
    return r,b,mu,v,coeff

l,h=A('0.00050'),A('0.00052')
for i in range(95):
    u=(l+h)/2
    if args(u)[2]*k<s:l=u
    elif args(u)[2]*k>s:h=u
    else: break
assert args(l)[2]*k<s<args(h)[2]*k
u=l.union(h)
r,b,mu,v,coeff=args(u)
bn=b-2*(r-1/r)
height=(b/bn)**k
q=A('5.15').union(A('5.17'))
unit=(2*k*v/A.pi()).sqrt()

def value(eta,t):
    real=5+eta*(r-1/r)*t.cos()-sum(w*(e*t).cos() for e,w in zip(E,coeff))
    imag=eta*(r+1/r)*t.sin()-sum(w*(e*t).sin() for e,w in zip(E,coeff))
    return C(real,imag)

def signed(eta,t):
    denominator=value(eta,t)
    phase=(-k*(denominator/b).log()-C(0,s*t)).exp()
    zeta=C(t.cos(),t.sin())
    # Normalize each factor as close to its center as practical.
    em1=C(-2*(t/2).sin()**2,t.sin())
    if eta>0:
        numerator=(1+q*r/(q*r-1)*em1)**2*(1+r/(1+r)*em1)
    else:
        numerator=((1+q*r*zeta)/(q*r-1))**2 *((1-r)-r*em1)/(1+r)
    return (numerator*phase).real

def arc(eta):
    core=A(0); budget=A(0)
    for i in range(2400):
        t=(A(i)/10**8).union(A(i+1)/10**8)
        core+=signed(eta,t)/10**8
    bound=((1+q*r)/(q*r-1))**2
    for a,z,h in [(24,200,1),(200,14000,4),(14000,100000,15),(100000,1580000,150)]:
        for i in range(a,z,h):
            end=min(i+h,z);tt=A(end)/10**6
            t=(A(i)/10**6).union(tt)
            den=abs(value(eta,t)).lower()
            if eta<0:
                mult=bound*((1-r)**2+r*tt**2).sqrt()/(1+r)
            else: mult=bound
            assert den>0
            budget+=(end-i)*mult*(b/den)**k/10**6
    core*=unit;budget=(budget*unit).upper()
    assert budget<A('.01')
    return core+A(0,budget)

positive=arc(1); negative=arc(-1)
print('n',n,'k',k,'s',s,'height',height.str(9),'positive',positive,'negative',negative,'sum',positive+negative)
assert height>980 and positive>A('.85') and negative<0 and positive+negative>A('.15')
