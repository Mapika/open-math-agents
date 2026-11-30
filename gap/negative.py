from flint import arb as A, arb_series as S, ctx
from math import comb
ctx.prec=2200
ctx.cap=703
M=6852224
D={0:1,1:-5,2:-1,3:1,5:1,23:1,1131:1}
lo,hi=A(3)/16,A(13)/64
for _ in range(ctx.prec-20):
    mid=(lo+hi)/2
    v=sum(d*mid**l for l,d in D.items())
    if v>0:lo=mid
    else:assert v<0;hi=mid
p=lo.union(hi)
R=S([-p*sum(comb(l,i+1)*d*p**(l-i-1) for l,d in D.items() if l>i) for i in range(703)])
Z=S([p,1])
# g_k represents the jet of (1+z) z^(k-3) R(z)^(-k) at z=p.
g=(1+Z)/R**3
step=Z/R
for k in range(3,703):
    assert all(g[i]>0 for i in range(k-2)), k
    g*=step
print('Negative offsets certified for k=3 through 702.')
