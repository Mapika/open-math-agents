"""Exact two-ply certificate for all vertex counts n >= 6."""
from functools import lru_cache
from itertools import product
from collections import Counter

# A state (a,b,c,H) counts piles of sizes 0,1,2 and lists other sizes.
high_shapes = ((),(3,),(3,4),(4,4),(4,5),(5,5),(7,),(8,),(9,))

def proposed(s):
    a,b,c,h = s
    assert (b+sum(h)) % 2 == 1
    if h == (): return True
    if h == (3,): return a == 0
    even = (a+b+c+len(h)) % 2 == 0
    if not even:
        if h == (7,): return b == c == 0
        if h == (8,): return c == 0 and (a == 1 or b == 1)
        if h == (9,): return a == c == 0
        return False
    if h == (3,4): return a == b == 0
    if h == (4,4): return a == 1
    if h == (4,5): return a == 1 and b >= 2 and c >= 1
    if h == (5,5): return a == 1 or (a == 0 and b == 1)
    if h == (7,): return b == c == 0 or (a == 1 and b >= 2)
    if h == (8,):
        return (c == 0 and b == 1) or (a == c == 0) or (a == 1 and b >= 1 and c >= 1) or (a == 0 and b == 1)
    if h == (9,): return (a == 0 and c == 1) or (a == 1 and b == 0) or a == b == 0
    return False

def adjacent(s,back=False):
    a,b,c,h=s
    cnt=Counter(h)
    cnt[0],cnt[1],cnt[2]=a,b,c
    sizes=[x for x in cnt if cnt[x]]
    for i in sizes:
        for j in sizes:
            if i==j and cnt[i]<2:continue
            ii,jj=(i+3,j-2) if back else (i-3,j+2)
            if min(ii,jj)<0:continue
            cnt[i]-=1;cnt[j]-=1;cnt[ii]+=1;cnt[jj]+=1
            yield (cnt[0],cnt[1],cnt[2],tuple(sorted(x for x in cnt if x>=3 for _ in range(cnt[x]))))
            cnt[i]+=1;cnt[j]+=1;cnt[ii]-=1;cnt[jj]-=1

def verify():
    targets=set()
    for h in high_shapes:
        for a,b,c in product(range(13),repeat=3):
            if a+b+c+len(h)<6 or (b+sum(h))%2==0:continue
            s=(a,b,c,h)
            if proposed(s):targets.add(s)
    parents={p for s in targets for p in adjacent(s,True)}
    candidates={s for p in parents for s in adjacent(p,True) if max(s[:3])<=8}
    candidates.update(s for s in targets if max(s[:3])<=8)
    @lru_cache(None)
    def has_response(p):
        return any(proposed(t) for t in adjacent(p))
    for s in sorted(candidates):
        truth=all(has_response(p) for p in adjacent(s))
        if truth!=proposed(s):raise AssertionError((s,truth))
    print(len(targets),len(parents),len(candidates),sum(map(proposed,candidates)),has_response.cache_info())
if __name__=='__main__':verify()
