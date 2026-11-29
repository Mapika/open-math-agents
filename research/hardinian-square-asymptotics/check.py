"""Direct checks of the square rules, Pascal-minor sum and confluent-row identity.

Run with Python 3.10 or later. No third-party packages are needed.
"""
from fractions import Fraction
from itertools import combinations
from math import comb, factorial, prod

def row_count(n, r):
    """Append complete rows, keeping every allowed last row with multiplicity."""
    if n - 1 < r:
        return 0
    ways = {(): 1}
    for i in range(n):
        nxt = {}
        for old, count in ways.items():
            def extend(row):
                j = len(row)
                if j == n:
                    nxt[row] = nxt.get(row, 0) + count
                    return
                lo, hi = max(0, max(i,j)-r), max(i,j)
                if old:
                    lo, hi = max(lo,old[j]), min(hi,old[j]+1)
                if j:
                    lo, hi = max(lo,row[-1]), min(hi,row[-1]+1)
                if old and j:
                    lo, hi = max(lo,old[j-1]), min(hi,old[j-1]+1)
                if i == j == n-1:
                    lo, hi = max(lo,n-1-r), min(hi,n-1-r)
                for v in range(lo,hi+1):
                    extend(row+(v,))
            extend(())
        ways = nxt
    return sum(ways.values())

def det(a):
    if len(a) == 1:
        return a[0][0]
    return sum((-1)**j * v * det([row[:j]+row[j+1:] for row in a[1:]])
               for j,v in enumerate(a[0]) if v)

def minor(k, i):
    return det([[comb(u,v) for v in i] for u in k])

def pascal_count(n, r):
    if r == 0:
        return 1
    selections = list(combinations(range(n-1),r))
    return sum(sum(minor(k,i) for i in selections)**2 for k in selections)

def vandermonde(xs):
    return prod(b-a for a,b in combinations(xs,2))

def consecutive(t,r):
    k = range(t,t+r)
    u = k[-1]
    selections = list(combinations(range(u+1),r))
    ordered = sum(minor(k,i) for i in selections)
    g = sum(vandermonde(i)*prod(comb(u,v) for v in i) for i in selections)
    m = r*(r-1)//2
    falling = prod(factorial(u)//factorial(u-j) for j in range(r))
    assert Fraction(ordered,2**sum(k)) == Fraction(2**m*g,falling*2**(r*u))

if __name__ == '__main__':
    for n in range(1,10):
        for r in range(min(5,n)+1):
            actual=row_count(n,r)
            assert actual == pascal_count(n,r),(n,r,actual)
        print('direct and minor counts agree through r =', min(5,n), 'at n =',n)
    for r in range(1,7):
        for t in range(6):
            consecutive(t,r)
    print('36 exact ordered-binomial Vandermonde identities agree')
