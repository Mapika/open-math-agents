from collections import Counter
from functools import cache
from math import comb
from time import monotonic

D1=((1,0),(-1,0),(0,1),(0,-1))
D2=tuple((i,j) for i in range(-2,3) for j in range(-2,3) if 0<abs(i)+abs(j)<=2)
def canon(S):
    a=min(x for x,y in S); b=min(y for x,y in S)
    return tuple(sorted((x-a,y-b) for x,y in S))
def shapes():
    Q={((0,0),)}; good=[]
    for size in range(2,5):
        Q={canon((*s,(x+dx,y+dy))) for s in Q for x,y in s for dx,dy in D2 if (x+dx,y+dy) not in s}
        for s in Q:
            if all(any((x+dx,y+dy) in s for dx,dy in D1) for x,y in s):good.append(s)
    return good
SH=shapes()
unit=sum(1<<(4*j) for j in range(16)); hi=8*unit
def fits(w,r):return (((r|hi)-w)&hi)==hi
def addpoly(n):
    k=n-3
    W={(x,y):sum(1<<(4*(4*i+j)) for i in range(4) for j in range(4) if i<=x<i+k and j<=y<j+k) for x in range(n) for y in range(n)}
    ds={}; L=Counter()
    for s in SH:
        h=max(x for x,y in s)+1; w=max(y for x,y in s)+1
        for a in range(n+1-h):
            for b in range(n+1-w):
                S=frozenset((a+x,b+y) for x,y in s)
                neighbors={(x+dx,y+dy) for x,y in S for dx,dy in D1 if (x+dx,y+dy) in W}
                if any(all((x+dx,y+dy) not in W or (x+dx,y+dy) in S for dx,dy in D1) for x,y in neighbors-S):continue
                wt=sum(W[pt] for pt in S)
                L[wt]+=2
                if len(s)==2:ds[S]=wt
    inc={}
    for S in ds:
        for pt in S:inc.setdefault(pt,[]).append(S)
    for S,v in ds.items():
        near={T for x,y in S for dx,dy in D2+((0,0),) for T in inc.get((x+dx,y+dy),())}
        for T in near:L[v+ds[T]]-=1
    return {w:l for w,l in L.items() if l}
def solve(L):
    R=4*unit
    cand=[[(w,l*((w>>(4*j))%16)) for w,l in L.items() if (w>>(4*j))%16] for j in range(16)]
    @cache
    def H(r):
        if not r:return 1
        # Pick the tightest positive window. A zero window never contributes to the derivative.
        j=min((j for j in range(16) if (r>>(4*j))%16),key=lambda j:((r>>(4*j))%16,len(cand[j])))
        num=sum(a*z for w,a in cand[j] if fits(w,r) and (z:=H(r-w)))
        den=2*((r>>(4*j))%16)
        assert num%den==0
        return num//den
    ans=H(R); return ans,H.cache_info().misses
if __name__=='__main__':
    import sys
    print('shapes',Counter(map(len,SH)),flush=True)
    for arg in sys.argv[1:]:
        n=int(arg);t=monotonic(); L=addpoly(n);print(n,len(L),'built',round(monotonic()-t,2),flush=True)
        print(n,solve(L),'seconds',round(monotonic()-t,2),flush=True)
