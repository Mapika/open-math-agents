"""Construct and check divisible permutations at triangular rows crossing powers of ten.

A permutation is stored as the ascending row with finitely many entries removed,
followed by a short explicit tail. The independent remainder calculation skips
each uninterrupted ascending run using exact binary concatenation.
"""
from functools import lru_cache
from math import gcd, isqrt
from random import Random
import argparse


def width(x):
    return len(str(x))


def remainder(n, lo, hi, boundary, tail):
    used = sorted(tail)
    assert len(set(used)) == len(tail) and all(lo <= x <= hi for x in tail)
    @lru_cache(None)
    def run(base, size):
        if size == 0:
            return 1, 0, 0
        if size == 1:
            return base % n, 1, 0
        k = size // 2
        p, s, v = run(base, k)
        q, t, w = run(base, size-k)
        return p*q % n, (s*q+t) % n, (v*q+k*t+w) % n
    acc = 0
    def append_interval(first, end):
        nonlocal acc
        for a, b in ((first, min(end, boundary)), (max(boundary, first), end)):
            if a < b:
                p, s, v = run(10**width(a), b-a)
                acc = (acc*p+a*s+v) % n
    start = lo
    for x in used:
        append_interval(start, x)
        start = x+1
    append_interval(start, hi+1)
    for x in tail:
        acc = (acc*10**width(x)+x) % n
    return acc


def construct(n, threshold):
    lo = n*(n-1)//2+1
    hi = lo+n-1
    if not lo < threshold <= hi:
        return 'uniform'
    if n < 1024:
        if n == 4:
            tail = [7,9,10,8]
        elif n == 14:
            tail = [95,97,100,101,104,105,102,92,94,103,93,99,96,98]
        else:
            tail = list(range(lo,hi+1))
            j = {45:0,141:4,447:8}[n]
            tail[0],tail[j] = tail[j],tail[0]
        assert remainder(n,lo,hi,threshold,tail)==0
        return 'small'
    u = n
    for p in (2,5):
        while u%p==0:
            u//=p
    a = n//u
    low,high,minor = (lo,threshold-1,threshold) if threshold-lo>=hi-threshold+1 else (threshold,hi,lo)
    d,e = width(low),width(minor)
    def multiple(v,k): return ((v+k-1)//k)*k
    z = multiple(low,a) if u>1 else multiple(lo,a)
    b = a//gcd(a,10**min(d,e))
    y = multiple(low if u>1 else lo,b)
    if y==z: y+=b
    assert (low if u>1 else lo)<=min(y,z)<=max(y,z)<=(high if u>1 else hi)
    if u==1:
        assert remainder(n,lo,hi,threshold,[y,z])==0
        return 'smooth'
    g = gcd(u,10**d-1)
    h = gcd(g,9)
    counts = [(u//g-1).bit_length(),(g//h-1).bit_length()]
    tail = [None]*(4*sum(counts)+(1 if counts[1] else 0))+[y,z]
    split = 4*counts[0]
    l = 2*counts[1]
    if l: tail[split+l]=minor
    widths = [width(x) if x is not None else d for x in tail]
    suffix = [0]*len(tail)
    for i in reversed(range(len(tail)-1)):
        suffix[i]=suffix[i+1]+widths[i+1]
    used = {y,z,minor}
    rng = Random(n)
    def signed(r,m):
        v = r if r<=m//2 else r-m
        if v==0: v=m
        return v if abs(v)<=n//3 else None
    def assign(pair,delta):
        left,right = pair
        start=low+max(0,-delta)
        while start in used or start+delta in used:
            start+=1
        assert max(start,start+delta)<=high
        tail[left],tail[right]=start,start+delta
        used.update((start,start+delta))
    switches=[[],[]]
    for phase,(mod,div,m) in enumerate(((u,g,u//g),(g,h,g//h))):
        for j in range(counts[phase]):
            if phase==0: pairs=[(4*j,4*j+1),(4*j+2,4*j+3)]
            else: pairs=[(split+2*j+i,split+l+1+2*j+i) for i in (0,1)]
            co=[]
            for left,right in pairs:
                diff=(pow(10,suffix[left],mod)-pow(10,suffix[right],mod))%mod
                assert gcd(diff,mod)==div
                co.append(diff//div)
            inv=pow(co[1],-1,m)
            while True:
                v=rng.randrange(m)
                delta1=signed(v,m)
                delta2=signed(((1<<j)-co[0]*v)*inv%m,m)
                if delta1 is not None and delta2 is not None: break
            assign(pairs[0],delta1)
            assign(pairs[1],delta2)
            switches[phase].append(pairs)
    assert all(x is not None for x in tail)
    for phase,div,m in ((1,h,g//h),(0,g,u//g)):
        c=remainder(n,lo,hi,threshold,tail)
        assert c%div==0
        selection=(-(c//div))%m
        for j,pairs in enumerate(switches[phase]):
            if (selection>>j)&1:
                for left,right in pairs:tail[left],tail[right]=tail[right],tail[left]
    assert remainder(n,lo,hi,threshold,tail)==0
    return f'{len(tail)} tail entries'


if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('last',type=int,nargs='?',default=40)
    args=parser.parse_args()
    for j in range(1,args.last+1):
        v=10**j
        n=(isqrt(8*v+1)-1)//2
        if n*(n+1)//2<v:n+=1
        print(j,n,construct(n,v),flush=True)
