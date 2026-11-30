"""Independent ball DFT and total-degree Taylor enclosure of the two-parity phase sum."""
from flint import acb as C, arb as R, ctx
from math import factorial
ctx.prec=220
K=27
M=6852224
N=500000000000
E=(2,4,22,1130)
pi=R.pi()
q=R('5.15494091339324059085 +/- 0.000000000000000000051')
def H(x):
    return x-5-1/x+sum(x**(-j) for j in (*E,M))
assert H(q.lower())<0<H(q.upper())
rows=[]
for sign in [1,-1]:
    for j in range(1,K+1):
        angle=C(0,2*j*pi)
        v=angle/M
        def step(v):
            P=5+sign*2*v.sinh()-sum((b*v).exp() for b in E)
            return (angle+P.log())/M
        for _ in range(18):
            v=step(v).mid()
        eps=(step(v)-v).abs_upper()*R(1001)/1000
        v+=C(R(0,eps),R(0,eps))
        assert v.abs_upper()<R(26)/10**6
        if sign==1 and j==1:
            w=v.imag
        inverse=sign*(-v).exp()
        derivative=M*(M*v).exp()-2*sign*v.cosh()+sum(b*(b*v).exp() for b in E)
        alpha=inverse*(1+inverse)*(q-inverse)**2*(M+1156)/(2*(q-1)**2*derivative)
        rows.append((j,alpha,-N*(v-C(0,j*w))))
nx=256
depth=11
half_x=pi/nx
for tleft,tright,nt in [(1,2,112),(2,11,190)]:
    ht=R(tright-tleft)/(2*nt)
    data=[]
    for j,a,rate in rows:
        h=C(0,-j*half_x)
        f=rate*ht
        mag=h.abs_upper()+f.abs_upper()
        coeff=[h**i*f**(l-i)/(factorial(i)*factorial(l-i)) for l in range(depth+1) for i in range(l+1)]
        data.append((a*h.exp(),rate,mag.exp()*mag**(depth+1)/factorial(depth+1),coeff))
    threshold=R(1)/10**14
    lowest=R(2)
    for it in range(nt):
        mid=tleft+ht*(2*it+1)
        base=[2*a*(r*mid).exp() for a,r,_,_ in data]
        rem=sum(b.abs_upper()*p[2] for b,p in zip(base,data))
        for parity in [1,-1]:
            left=[b for b in base[:K]]
            right=[parity*b for b in base[K:]]
            for d in range(len(data[0][3])):
                vec=[C(0)]+[left[j]*data[j][3][d]+right[j]*data[j+K][3][d] for j in range(K)]+[C(0)]*(nx-K-1)
                moment=C.dft(vec)
                if d==0: bound=[1-rem+c.real for c in moment]
                else: bound=[a-c.real.abs_upper() for a,c in zip(bound,moment)]
            lower=min(x.lower() for x in bound)
            assert lower>threshold,(it,tleft,parity,lower)
            if lower<lowest:lowest=lower
        if it%50==0: print('step',tleft,it,lowest,flush=True)
    print('CERTIFIED',tleft,tright,nt,nx,lowest,flush=True)
