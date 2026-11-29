"""Check whole-interval maxima calculated by two independent finite methods."""
from functools import cache
from math import comb

Q = 2**64
def numerator(d):
    low, high = 0, Q
    while high-low > 1:
        m = (low+high)//2
        if m*Q**(d-1)+m**d <= Q**d:
            low = m
        else:
            high = m
    return low

def check(d):
    u = numerator(d)
    zero = (0, 0, 0)
    def join(a, b):
        return a[0]+b[0], min(a[1],a[0]+b[1]), max(a[2],a[0]+b[2])
    def run(c, x):
        return c*x,min(c*x,0),max(c*x,0)
    @cache
    def pascal(m,j):
        if j==0:
            return run(1,-u)
        if j==m:
            return run(1,Q-u)
        return join(pascal(m-1,j),pascal(m-1,j-1))
    g=list(range(1,d+1))
    while g[-1]<90000:
        g.append(g[-1]+g[-d])
    a=[0,1,1]
    for n in range(3,g[-1]+1):
        t=n-1
        for _ in range(d):
            t=a[t]
        a.append(a[t]+a[n-t])
    total=0
    for r in range(d,len(g)-1):
        l=r-d+1
        v=zero
        for j in reversed(range(l//d+1)):
            m=l-(d-1)*j
            c=sum(comb(m-b,j) for b in range(1,d) if m-b>=j)
            v=join(v,join(run(c,Q-u),pascal(m,j)))
        shift=a[g[r]]*Q-u*g[r]
        actual=[a[n]*Q-u*n for n in range(g[r],g[r+1]+1)]
        assert (shift+v[1],shift+v[2])==(min(actual),max(actual))
        total+=1
    return len(a)-1,total
if __name__=="__main__":
    results=[check(d) for d in range(2,13)]
    print(results)
    print('terms:',sum(x for x,y in results),'complete intervals:',sum(y for x,y in results))
