"""Five distinct endpoints at all (3,5)-smooth orders. Python 3.9+.
Run with five_support.py, seven.py and support_bound.py in the same directory.
"""
from collections import defaultdict,Counter
from functools import cache
from itertools import combinations, product
from math import gcd
from five_support import support
from seven import coordinates, dot
stats=Counter()
def normalize(f):
    if not f:return ()
    v,c=max(f,key=lambda row:(abs(row[1]),row[0]))
    d=gcd(*(a for _,a in f))*(1 if c>0 else -1)
    return tuple(sorted((tuple(b-a for a,b in zip(v,w)),e//d) for w,e in f))
def canonical(polys,neq):
    P={normalize(f) for f in polys if f}
    if any(len(f)==1 for f in P) or any(not any(v) for v in neq):return False
    if not P or (not neq and all(sum(c for v,c in f)==0 for f in P)):return True
    C=coordinates({v for f in P for v,c in f}|set(neq))
    P=tuple(sorted(tuple((C[v],c) for v,c in f) for f in P))
    E=tuple(sorted({max(C[v],tuple(-x for x in C[v])) for v in neq}))
    return P,E
@cache
def dirs(p,r):
    return tuple(v for v in product(range(p),repeat=r) if next((t for t in reversed(v) if t),0)==p-1)
def split(f,u,p):
    out=[[] for i in range(p)]
    for v,c in f:out[dot(u,v)%p].append((v,c))
    return out
def subtract(G):
    # Equal bin sums, obtained via X^(p-1)+...+1 over the other primary field.
    anchor=min(range(len(G)),key=lambda i:len(G[i]))
    return [G[j]+[(v,-c) for v,c in G[anchor]] for j in range(len(G)) if j!=anchor and (G[j] or G[anchor])]
def measure(P,E):return sum(len(f)*(len(f)-1)//2 for f in P)+len(E)
def forced(P):
    return {v for f in P if sum(c for v,c in f)==0 and min(sum(c>0 for v,c in f),sum(c<0 for v,c in f))==1 for v,_ in f}
def check(ps,P,E,old=None):
    s=canonical(P,E)
    if isinstance(s,bool):return s
    if old is not None:assert measure(*s)<old
    return solve(ps,*s)
@cache
def solve(ps,P,E):
    stats[('ranks',ps,len(P[0][0][0]))]+=1
    old=measure(P,E)
    F=forced(P)
    if any(e in F or tuple(-x for x in e) in F for e in E):return False
    r=len(P[0][0][0])
    if len(ps)==1:
        p=ps[0]
        for u in dirs(p,r):
            if any(dot(u,v)%p for v in F):continue
            still=tuple(e for e in E if dot(e,u)%p==0)
            terminal=not still; higher=True; children=[]
            for f in P:
                g=split(f,u,p);w=[sum(c for v,c in b) for b in g]
                terminal &= len(set(w))==1
                higher &= all(x%p==0 for x in w)
                if not terminal and not higher:break
                children.extend(b for b in g if b)
            if terminal or higher and check(ps,children,still,old):return True
        return False
    p,q=ps
    if check((q,),P,E) or check((p,),P,E):return True
    return mixed(ps,P,E,F,old,r)

def mixed(ps,P,E,F,old,r):
    p,q=ps
    for u in dirs(p,r):
        if any(dot(u,v)%p for v in F):continue
        live=tuple(e for e in E if dot(u,e)%p==0)
        G=[split(f,u,p) for f in P]
        # p-component order exactly p; q order arbitrary
        if check((q,),[eq for g in G for eq in subtract(g)],live):return True
        # order at least p^2: all nonempty p-slices vanish separately.
        B=[b for g in G for b in g if b]
        if any(len(b)==1 for b in B):continue
        for h in dirs(q,r):
            if any(dot(h,v)%q for v in F):continue
            left=tuple(e for e in live if dot(h,e)%q==0)
            H=[split(b,h,q) for b in B]
            # q-component order exactly q; p arbitrary on translated slices.
            if check((p,),[eq for g in H for eq in subtract(g)],left):return True
            # both primary orders at least squared: each joint slice vanishes.
            bs=[b for g in H for b in g if b]
            if not any(len(b)==1 for b in bs) and check(ps,bs,left,old):return True
    return False
if __name__=='__main__':
    f=[(v[1:][::-1],c) for v,c in support().items()]
    e=[tuple(int(k==i)-int(k==j) for k in range(4,0,-1)) for i,j in combinations(range(5),2)]
    assert not check((3,5),[f],e)
    print('All orders with prime divisors 3 or 5 excluded for five distinct endpoints.')
    print('Cached systems:', solve.cache_info().currsize)
    print('Mixed systems by rank:', {r:stats['ranks',(3,5),r] for r in (2,3,4)})
