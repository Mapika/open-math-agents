from math import comb
from functools import lru_cache

def binom(r,j):return comb(r,j) if r>=j>=0 else 0
@lru_cache(None)
def W(r,j):
    if not r>=j>=0:return b''
    if j==0:return b'0'
    if j==r:return b'1'
    return W(r-1,j)+W(r-1,j-1)

def predicted(l):
    chunks=[]
    for j in range(l//3,-1,-1):
        m=l-2*j
        chunks+=[b'1'*(binom(m-1,j)+binom(m-2,j)),W(m,j)]
    return b''.join(chunks)

g=[1,2,3]
while len(g)<39:g.append(g[-1]+g[-3])
a=[0,1,1]
for n in range(3,g[-1]+2):
    v=a[a[a[n-1]]]
    a.append(a[v]+a[n-v])
for r in range(4,len(g)-1):
    obs=bytes(48+a[i]-a[i-1] for i in range(g[r]+1,g[r+1]+1))
    assert obs==predicted(r-2)
    assert a[g[r]]==g[r-1] and a[g[r]+1]>g[r-1]
print('All intervals for r = 4 through',len(g)-2,'agree; largest checked n =',g[-1])
for r in range(2,11):
    print(r,g[r],a[g[r]],a[g[r]+1])
