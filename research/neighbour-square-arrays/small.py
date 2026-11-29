from collections import defaultdict
from functools import cache

def small(n):
    if n==5:return 1
    k=n-3; M=(1<<n)-1
    rows=defaultdict(list); lonely={}
    for r in range(M+1):
        s=tuple(((r>>j)&((1<<k)-1)).bit_count() for j in range(4))
        if max(s)>4:continue
        rows[s].append(r)
        # A cell with no matching horizontal neighbour must match vertically.
        same=(~(r^(r<<1)) & (M-1)) | (~(r^(r>>1)) & (M>>1))
        lonely[r]=M&~same
    def okay(prev,cur,nxt):return not (lonely[cur] & (prev^cur) & (nxt^cur))
    @cache
    def choices(rem):
        return [(rs,tuple(x-y for x,y in zip(rem,s))) for s,rs in rows.items()
                if all(x>=y for x,y in zip(rem,s))]
    def interior(top,bot,rem):
        if len(top)==k:
            return int(not any(rem) and okay(*top[-2:],bot[0]) and okay(top[-1],*bot[:2]))
        ans=0
        for rs,left in choices(rem):
            if len(top)==k-1 and any(left):continue
            for r in rs:
                if okay(*top[-2:],r):ans+=interior((*top,r),bot,left)
        return ans
    def borders(top,bot,rem):
        i=len(top)
        if i==3:return interior(top,bot,rem)
        ans=0
        for rs,left in choices(rem):
            if i==2 and k==3 and any(left):continue
            vt=[r for r in rs if i==0 or
                (i==1 and okay(r,top[0],r)) or (i==2 and okay(top[0],top[1],r))]
            vb=[r for r in rs if i<2 or (okay(bot[0],bot[1],r) and okay(bot[1],r,bot[1]))]
            for a in vt:
                for b in vb:ans+=borders((*top,a),(*bot,b),left)
        return ans
    return borders((),(),(4,)*4)
