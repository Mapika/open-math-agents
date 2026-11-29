"""Exact free-standing sieve and positive binary-form check for the discriminant 1272 family."""
from math import isqrt, gcd, prod
from itertools import product
from sys import argv

def primes(n):
    s=bytearray([1])*(n+1);s[:2]=bytes(2)
    for p in range(2,isqrt(n)+1):
        if s[p]:
            a=p*p;s[a::p]=bytes(1+(n-a)//p)
    return s

def values(a,b,c,N):
    for y in range(1,1+isqrt((N-1)//c)):
        for x in range(1,(isqrt((b*y)**2+4*a*(N-c*y*y))-b*y)//(2*a)+1):
            yield a*x*x+b*x*y+c*y*y,x,y

def chi(n,p):
    return {p-1:-1,1:1,0:0}[pow(n,(p-1)//2,p)]

if __name__=='__main__':
    N=int(argv[1]) if len(argv)>1 else 2000000
    ps=primes(N)
    target={p for p in range(11,N+1,24) if ps[p] and chi(p,53)==-1}
    reps={p:(x,y) for p,x,y in values(2,36,3,N) if p in target}
    assert set(reps)==target
    local={p for p in target if chi(p,17)==1 and (-1 in (chi(p,5),chi(p,11)))}
    prior=[(1,1,1),(1,4,2),(14,36,147),(1,25,5),
           (9,25,15),(3,25,45),(1,1,64),(2,1,32),(4,1,16),(8,1,8)]
    hitsets=[{p for p,x,y in values(*q,N) if p in target} for q in prior]
    assert not (local & set().union(*hitsets[:4]))
    omitted=sorted(local-set().union(*hitsets))
    for p in omitted[:6]:
        x,y=reps[p];t=(2*x*x,36*x*y,3*y*y);assert sum(t)==p and prod(t)==(6*x*y)**3
        print(p,x,y,t)
    print('bound',N,'all target primes',len(target),'congruence-disjoint from Jagy',len(local),'also omitted by all displayed positive cube forms of Speyer',len(omitted))
