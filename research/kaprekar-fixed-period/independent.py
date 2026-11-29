"""Independent universal checker using interleaved cumulative digit boundaries."""
from functools import lru_cache
from concurrent.futures import ProcessPoolExecutor
import islpy as isl
import sys
V=tuple(tuple(int(i==j) for j in range(7)) for i in range(7))
O=(0,)*7; one=V[-1]
@lru_cache(160000)
def add(a,b): return tuple(x+y for x,y in zip(a,b))
@lru_cache(160000)
def sub(a,b): return tuple(x-y for x,y in zip(a,b))
def const(x): return (0,)*6+(x,)
sp=isl.Space.create_from_names(isl.DEFAULT_CONTEXT,set=['a','b','c','d','e','z'])
loc=isl.LocalSpace.from_space(sp)
@lru_cache(30000)
def cn(f,eq):
    k=(isl.Constraint.equality_alloc if eq else isl.Constraint.inequality_alloc)(loc).set_constant_val(f[-1])
    for i,c in enumerate(f[:-1]):
        if c:k=k.set_coefficient_val(isl.dim_type.set,i,c)
    return k
def cut(P,f,eq=False):
    if f[:-1]==O[:-1]:return P if (f[-1]==0 if eq else f[-1]>=0) else None
    Q=P.add_constraint(cn(f,eq))
    return None if Q.is_empty() else Q
def step(h,dom):
    C=[O]
    for v in h:C.append(add(C[-1],v))
    N=C[-1]; R=[sub(N,c) for c in C]
    def scan(i,j,prev,P,us):
        if i==j:
            S=list(us)
            # us holds lengths for differences 9 down to 1. A strict test
            # chooses the first and last nonempty segment, even at zero digit counts.
            def endpoint(P,start,move,stop):
                for u in range(start,stop,move):
                    Q=cut(P,sub(S[u],one))
                    if Q is not None: yield u,Q
                    P=cut(P,S[u],True)
                    if P is None:return
            middle=sub(N,add(prev,prev))
            base=[O]+list(reversed(S))
            w=[add(base[d],base[9-d]) for d in range(10)]
            w[9]=add(w[9],middle)
            for first,Q in endpoint(P,0,1,9):
                for last,T in endpoint(Q,8,-1,first-1):
                    H,L=9-first,9-last
                    if H==1:
                        T=cut(T,sub(prev,const(2)))
                        if T is None:continue
                    q=w.copy()
                    q[9-H]=sub(q[9-H],one); q[10-H]=add(q[10-H],one)
                    q[L]=sub(q[L],one); q[L-1]=add(q[L-1],one)
                    yield tuple(q),T
            return
        l,r=C[i+1],R[j]
        q=cut(P,sub(r,l))
        if q is not None:yield from scan(i+1,j,l,q,us+(sub(l,prev),))
        q=cut(P,sub(sub(l,r),one))
        if q is not None:yield from scan(i,j-1,r,q,us+(sub(r,prev),))
    yield from scan(0,9,O,dom,())
def offsets():
    ds=set()
    for H in range(1,10):
        for L in range(1,H+1):
            a=[0]*10
            for i,v in [(9-H,-1),(10-H,1),(L,-1),(L-1,1)]:a[i]+=v
            ds.add(tuple(a[9-i]-a[i] for i in range(1,5)))
    return sorted(ds)
families={(0,0,0,0):'a>=1 and z>=0 and b>z and c>z and d>=z and e>z and (b!=c or c!=e)',(1,-2,1,0):'a=0 and b=0 and z=0 and c>=2 and d>=1 and e>=1',(1,0,1,-1):'a=1 and c=0 and z=-1 and b>=0 and d>=1 and e>=2',(2,-1,0,0):'a=1 and e=0 and z=-1 and b>=0 and c>=2 and d>=1'}
def check(index):
    ds=offsets(); delta=ds[index]
    h=V[:5]+tuple(add(V[i],const(delta[i-1])) for i in (4,3,2,1))+(add(V[0],V[5]),)
    P=isl.BasicSet.universe(sp)
    for cond in h+(add(V[5],const(2)),):P=cut(P,cond)
    F=isl.Set.empty(sp);T=isl.Set.empty(sp)
    def close(hp,Q):
        for a,b in zip(h,hp):
            Q=cut(Q,sub(a,b),True)
            if Q is None:return
        return Q
    tally=[0]*3
    for x,Q in step(h,P):
        tally[0]+=1
        fix=close(x,Q)
        if fix is not None:F=F.union(fix)
        for y,Y in step(x,Q):
            tally[1]+=1
            for z,Z in step(y,Y):
                tally[2]+=1
                hit=close(z,Z)
                if hit is not None:T=T.union(hit)
    want=isl.Set.read_from_str(isl.DEFAULT_CONTEXT,'{ [a,b,c,d,e,z]: '+families.get(delta,'1=0')+' }')
    actual=T.subtract(F)
    if not actual.is_equal(want):raise RuntimeError((index,delta,actual.subtract(want),want.subtract(actual)))
    return (index,delta,tally)
if __name__=='__main__':
    jobs=int(sys.argv[1])
    with ProcessPoolExecutor(jobs) as pool:
        tasks=[pool.submit(check,i) for i in range(21)]
        from concurrent.futures import as_completed
        for t in as_completed(tasks):print(t.result(),flush=True)
