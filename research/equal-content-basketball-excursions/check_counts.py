from math import comb
from itertools import product
from pathlib import Path

def count(n):
    # (1-z)^(-2n) has constant term one also when n=0.
    def neg(j):return 1 if j==0 else comb(2*n+j-1,j)
    coeff=sum(comb(n,j)**2*comb(3*n+1,k)*neg(n-j-k)
              for j in range(n+1) for k in range(n-j+1))
    a,b=divmod(comb(5*n,n)*comb(4*n+1,n)*coeff,4*n+1)
    assert b==0
    return a

def walks(n):
    dp={(0,0,0,0):1}
    for v in product(range(n+1),repeat=4):
        if v==(0,0,0,0):continue
        if v[0]+2*v[1]-v[2]-2*v[3]<0:continue
        dp[v]=sum(dp.get(tuple(x-(i==j) for i,x in enumerate(v)),0)
                 for j in range(4) if v[j])
    return dp[(n,)*4]*comb(5*n,n)

if __name__=='__main__':
    for n in range(11):assert count(n)==walks(n)
    vals=[tuple(map(int,l.split())) for l in Path('b215570.txt').read_text().splitlines() if l and l[0].isdigit()]
    for n,v in vals:assert count(n)==v
    print("Agrees with direct equal-content DP at n=0..10 and all",len(vals),"published terms.")
