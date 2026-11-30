"""Test the offset-three formula from the original integer divisor products."""
from fractions import Fraction
from math import isqrt,prod
from verify import prime,proper_divisors,vp

def f(h):
    b=vp(h,2)
    u=h//2**b
    tau=len(proper_divisors(u))+(1 if u==1 else 2)
    return (b//2+1)*tau-int(b%2==0)

def verify(N=12000):
    d=[proper_divisors(i) for i in range(N+2)]
    c=[Fraction(1)]*(N+1)
    for n in range(2,N+1):
        c[n]=Fraction(n,prod(c[i] for i in d[n-1]+d[n+1]))
    checks,smooth,through6=0,0,0
    for p in range(7,N//4+2):
        if not prime(p):
            continue
        for h in range(2,(N+3)//(2*p)+1):
            for s in [-1,1]:
                n=2*p*h+3*s
                if n>N or n>(p-2)**2:
                    continue
                r=c[n]/n
                v=vp(r.numerator,p)-vp(r.denominator,p)
                pred=f(h)+(f(h//2) if h%2==0 else 0)-(f(h//3) if h%3==0 else 0)
                assert v==pred and v>0,(n,p,h,s,v,pred)
                checks+=1
                through6+=h%3==0
                smooth+=all(q*q<n+1 for a in [n-1,n+1] for q in d[a] if prime(q))
    print(f"N={N}, comparisons={checks}, H2={smooth}, canceling branch={through6}")

if __name__=='__main__':
    verify()
