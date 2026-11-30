"""Exact five-vertex projection tests, using integer cyclic polynomials."""
from itertools import permutations, product, combinations
from math import gcd
from functools import lru_cache
from collections import Counter

def remainder(a,b):
    a=list(a)
    while len(a)>=len(b):
        k=len(a)-len(b); c=a[-1]
        if c:
            for i,x in enumerate(b):a[i+k]-=c*x
        a.pop()
    return a
@lru_cache(None)
def phi(n):
    f=[-1]+[0]*(n-1)+[1]
    for d in range(1,n):
        if n%d:continue
        b=phi(d); q=[0]*(len(f)-len(b)+1)
        for i in range(len(q)-1,-1,-1):
            q[i]=f[len(b)-1+i]
            for j,x in enumerate(b): f[j+i]-=q[i]*x
        assert not any(f);f=q
    return tuple(f)
def plus(*polys):
    a=Counter()
    for p in polys:a.update(p)
    return {m:c for m,c in a.items() if c}
def times(p,q):
    out=Counter()
    for (u,j),a in p.items():
        for (v,k),b in q.items():out[u+v,(j+k)%3]+=a*b
    return dict(out)
def inv(t):return (-t[0],-t[1]%3)
def mono(t,c=1):return {t:c}
def neg(p):return {t:-c for t,c in p.items()}
def physical(r,s,e,f):
    def U(r,s):
        return plus(mono(r),mono(inv(r)),mono(s),mono(inv(s),-1))
    A=U(r,s); B=U(r,inv(s)); E=plus(mono(e),mono(f)); Ec=plus(mono(inv(e)),mono(inv(f)))
    C=plus(times(mono(e,2),mono(inv(f))),times(mono(f,2),mono(inv(e))))
    return plus(times(A,B),neg(times(Ec,A)),neg(times(E,B)),C)
def zero105(r,s,e,f):
    vals=[0]*105
    for (j,_),c in physical(*[(i,0) for i in [r,s,e,f]]).items():vals[j%105]+=c
    return not any(remainder(vals,phi(105)))
def binary105():
    N=105; C=phi(N); masks=[]
    for i in range(N):
        a=[0]*N;a[i]+=1;a[-i%N]+=1
        v=remainder(a,C);masks.append(sum((c&1)<<j for j,c in enumerate(v)))
    pairs={}
    for e,f in combinations(range(N),2):pairs.setdefault(masks[e]^masks[f],[]).append((e,f))
    checked=0
    for r in range(1,N):
        if gcd(r,N)!=r:continue
        for s in range(N):
            for e,f in pairs.get(masks[r]^masks[s],[]):
                if len({r,-r%N,s,e,f})<5:continue
                checked+=1
                assert not zero105(r,s,e,f),(r,s,e,f)
    return checked
def norm(f):
    m=min(j for j,k in f); M=max(j for j,k in f)
    a=[0]*(M-m+1);b=list(a)
    for (j,k),c in f.items():
        if k<2:
            (a if k==0 else b)[j-m]+=c
        else:
            a[j-m]-=c;b[j-m]-=c
    # norm of A+B ω equals A²-AB+B².
    out=[0]*(2*(M-m)+1)
    for i,u in enumerate(a):
        for j,v in enumerate(a):out[i+j]+=u*v-u*b[j]+b[i]*b[j]
    while out and not out[-1]:out.pop()
    while out and not out[0]:out.pop(0)
    assert out
    return out
def cosets():
    checked=0;mxd=0;possible=set();polys=set()
    for u,v in product([1,-1],repeat=2):
        t=(u,u%3);w=(v,2*v%3)
        for s,e,f in permutations([(0,0),t,w]):
            G=norm(physical((1,0),s,e,f));D=len(G)-1
            polys.add(tuple(G));mxd=max(mxd,D);checked+=1
            for n in range(1,D*D+1,2):
                if not any(remainder(G,phi(n))):
                    possible.add(n)
                    assert 105%n==0,(n,s,e,f)
    def polynomial_product(*factors):
        result=[1]
        for factor in factors:
            row=[0]*(len(result)+len(factor)-1)
            for i,a in enumerate(result):
                for j,b in enumerate(factor):
                    row[i+j]+=a*b
            result=row
        return tuple(result)
    c1,c3,c6=phi(1),phi(3),phi(6)
    expected={polynomial_product(c6,c6,c6,c3),polynomial_product(c1,c1,c6,c6,c3),polynomial_product(c6,c6,c3,c3)}
    assert {tuple(c//gcd(*f) for c in f) for f in polys}==expected
    assert checked==24 and mxd==8 and possible=={1,3}
    return checked,mxd,sorted(possible),len(polys)
if __name__=='__main__':
    cases=binary105()
    assert cases==240
    print('Binary-compatible cases at 105:',cases)
    print('templates, maximum norm degree, retained orders, distinct norms:',cosets())
