"""Count square supports from a local catalogue and their exact edge assignments."""
from itertools import product
import subprocess
import sys
from collections import Counter
from functools import lru_cache
def stripe(s,d,i,j):return (i+s*j-d)%3==0
def local(n):
    rows=subprocess.check_output([sys.argv[1],str(n+1)],text=True).splitlines()
    for row in rows:
        mask,count=map(int,row.split())
        yield tuple((mask>>(n*n-1-k))&1 for k in range(n*n)),count
def learn():
    n=7
    phases=list(product((-1,1),range(3))); corners={}
    for bits,_ in local(n):
        poss=[]
        for s,d in phases:
            delta={(i,j) for i in range(n) for j in range(n)
                 if bits[n*i+j]!=stripe(s,d,i,j)}
            if len(delta)<=4 and all(min(i,n-1-i)<=2 and min(j,n-1-j)<=2 for i,j in delta):poss.append((s,d,delta))
        assert len(poss)==1
        s,d,delta=poss[0]
        for i,j in product((0,1),repeat=2):
            U=tuple(sorted((abs(x-6*i),abs(y-6*j)) for x,y in delta if abs(x-6*i)<=2 and abs(y-6*j)<=2))
            corners.setdefault((s,d,i,j),set()).add(U)
    for s,d in phases:
        for di,dj in ((1,0),(0,1)):
            for t,e in phases:
                if (s,d)==(t,e):continue
                assert sum(stripe(s,d,i,j)!=stripe(t,e,i,j) for i in range(7-di) for j in range(7-dj))>8
    return corners
def boards(n,opts):
    shapes=set()
    for s,d in product((-1,1),range(3)):
        base=frozenset((i,j) for i in range(n) for j in range(n) if stripe(s,d,i,j))
        corners=list(product((0,1),repeat=2));choices=[]
        for i,j in corners:
            # Translate the origin of the local seven-square window at this corner.
            phase=(d-(n-7)*i-s*(n-7)*j)%3
            choices.append(opts[s,phase,i,j])
        for chosen in product(*choices):
            changes=frozenset((abs((n-1)*i-x),abs((n-1)*j-y)) for (i,j),U in zip(corners,chosen) for x,y in U)
            shapes.add(base^changes)
    return shapes
def mul(u,v):
    return [sum(u[i]*v[k-i] for i in range(k+1)) for k in range(5)]
@lru_cache(None)
def port(count,leaf):
    ans=[1,0,0,0,0]
    for _ in range(count):ans=mul(ans,[1,1,1,1,0])
    if leaf:ans[0]=0
    return ans
def weight(n,z):
    if any((r+1,c) in z or (r,c+1) in z for r,c in z):return 0
    active={(i,j) for i in range(n) for j in range(n)}-z
    ways=4
    while active:
        q=[active.pop()];V=E=0;ports=[];leaf=False
        while q:
            i,j=q.pop();V+=1;b=0;d=0
            for p in ((i-1,j),(i+1,j),(i,j-1),(i,j+1)):
                a,c=p
                if not(0<=a<n and 0<=c<n):b+=1
                elif p not in z:
                    d+=1
                    if p in active:active.remove(p);q.append(p)
            E+=d
            if d<=1:leaf=True
            if b or d<=1:ports.append((b,d<=1))
        if E>2*V:return 0
        if E==2*V:
            if leaf:return 0
            ways*=3
        else:
            assert E==2*V-2
            f=[1,0,0,0,0]
            for b,l in ports:f=mul(f,port(b,l))
            ways*=f[4]
        if ways==0:return 0
    return ways
def main():
    catalogue=learn()
    measured={1:256}
    for n in range(2,8):
        measured[n]=0
        for mask,c in local(n):
            z=frozenset((k//n,k%n) for k,b in enumerate(mask) if b)
            assert weight(n,z)==c
            measured[n]+=c
    for n in range(7,43):
        candidates=boards(n,catalogue)
        total=sum(weight(n,s) for s in candidates)
        if n==7:assert total==measured[n]
        measured[n]=total
        if n>=8:assert total==100*measured[n-3],n
    assert [measured[i] for i in range(1,8)]==[256,1060,5136,32920,118936,484704,3270240]
    print("Verified initial values and every finite recurrence comparison through 42.")
    print("Counts through 10:", [measured[i] for i in range(1,11)])
if __name__=='__main__':main()
