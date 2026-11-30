"""144-bit check of the signed central arc on an independent radial grid."""
from flint import acb, arb as A, ctx
ctx.prec=144
E=[2,4,22,1130]
def derivatives(z,n):
    return [int(j==0)*5+z.exp()-(-1)**j*(-z).exp()-sum(e**j*(e*z).exp() for e in E) for j in range(n+1)]
threshold=A(7)/2
normal=(2*A.pi()).sqrt()
worst=10
maxvar=0
for i in range(-750,100):
    u=(A(i)/250000).union(A(i+1)/250000)
    b,d,dd=derivatives(u,2)
    var=(d/b)**2-dd/b
    assert var>0 and var<3*10**7
    maxvar=max(maxvar,float(var.upper()))
    h=threshold/(2000*var.lower()).sqrt()
    path=acb(u,A(0,h.upper()))
    bb,p,s,g=derivatives(path,3)
    # Use derivatives of log on a disk avoiding zero. The same branch
    # continues from the positive real axis by the verified positive real part.
    assert bb.real>0
    third=abs((g*bb**2-3*p*s*bb+2*p**3)/bb**3).upper()
    total=A(0)
    for j in range(128):
        v=(j*threshold/128).union((j+1)*threshold/128)
        eps=(third/(var.lower()**(A(3)/2))*v.upper()**3/(6*A(2000).sqrt())).upper()
        ang=eps.cos().lower() if eps<A.pi() else A(-1)
        real=ang*((-eps).exp() if ang>0 else eps.exp())
        err=(4*v.upper()/(2000*var.lower()).sqrt())*eps.exp()
        total+=((real-err)*(-v*v/2).exp()).lower()
    val=total*2*threshold/(128*normal)
    worst=min(worst,float(val.lower()))
    assert val>A('.9')
print('central arc min',worst,'variance max',maxvar)
