"""Independent interval upper bounds for the sum over all omitted packets."""
from flint import arb as A,ctx
ctx.prec=128
M=6852224; E=(2,4,22,1130)
first,last=68522238,4799999999
assert [divmod(n+4,M) for n in (first,last)]==[(10,2),(700,3443203)]
u=A(61)/100000; v=A(1)/2000; inner=A(9)/10; outer=A('1.000605424862')
b=lambda r:5-abs(r-1/r)-sum(r**e for e in E)
bv=b(v.exp()); bi=b(inner)
assert A(1)/5<bv<1 and bi>1 and v.exp()<outer
assert (1+A('5.17')*v.exp())**2*(1+v.exp())<100
assert 2*inner*(2+inner*2*A('5.17'))*(1+inner)<100
lw=u*(M-1)+701*A(5).log()
# Earlier packets are bounded on exp(v), with their geometric sum retained.
logs=[A(100).log()+701*A(5).log()-700*bv.log()+(u-v)*(M-1)-v*M-(1-bv*(-v*M).exp()).log(),
      A(10**7).log()-first*outer.log()+lw,
      A(100).log()+(M+1)*inner.log()+lw-(1-inner**M).log(),
      A(200).log()-(M-1)*inner.log()-M*A(5).log()+lw]
print('endpoint quotient/remainder',divmod(first+4,M),divmod(last+4,M)); print('normalizer log upper',lw.str(12))
for j,l in enumerate(logs): print('log upper',j,l.str(15))
assert sum(l.exp() for l in logs)<A('1e-100')
