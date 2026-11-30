"""Independent direct rational valuation tests for Granvik's displaced test."""
from collections import Counter
from fractions import Fraction
from math import isqrt, prod

def proper_divisors(m):
    ds = set()
    for d in range(2, isqrt(m)+1):
        if m%d==0:
            ds.update((d,m//d))
    return sorted(ds)

def prime(p):
    return p >= 2 and not proper_divisors(p)

def vp(a,p):
    v = 0
    while a % p == 0:
        a //= p
        v += 1
    return v

def verify(N=2500):
    C=[Fraction(1)]*(N+1)
    D=[proper_divisors(i) for i in range(N+2)]
    for n in range(2,N+1):
        C[n] = Fraction(n,1) / prod(C[d] for d in D[n-1]+D[n+1])
    checks=Counter()
    for p in range(5,N//6+2):
        if not prime(p):
            continue
        for k in range(2,(N+2)//(3*p)+1):
            for s in [-1,1]:
                n=3*p*k+2*s
                if n>N or n>(p-1)**2:
                    continue
                v=C[n]/n
                y=p*k+s
                w=C[y]
                actual=vp(v.numerator,p)-vp(v.denominator,p)
                inherited=vp(w.denominator,p)-vp(w.numerator,p)
                assert actual==inherited and actual>0
                checks['displaced']+=1
                if all(d*d<n+1 for m in [n-1,n+1] for d in D[m] if prime(d)):
                    checks['smooth witnesses']+=1
        if p%30==23 and (n:=(p*p+p-4)//2)<=N:
            assert C[n]!=n and D[n-1] and D[n+1]
            assert all(d*d<n+1 for m in [n-1,n+1] for d in D[m] if prime(d))
            checks['progression']+=1
    print('exact rational tests',N,dict(checks))

if __name__=='__main__':
    verify()
