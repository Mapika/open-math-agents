from math import isqrt
from sys import argv

def primes(limit):
    sieve=bytearray(b'\x01')*(limit+1)
    sieve[:2]=b'\x00\x00'
    for p in range(2,isqrt(limit)+1):
        if sieve[p]: sieve[p*p::p]=bytes((limit-p*p)//p+1)
    return sieve

def simple_factors(m,spf):
    while m>1:
        p=spf[m] or m
        e=0
        while m%p==0:
            e+=1; m//=p
        yield p,e

def signature_minima(m,spf):
    A={():1}; high=0
    for p,e in simple_factors(m,spf):
        high=max(high,e)
        nxt={}
        for s,rep in A.items():
            v=rep
            for j in range(e+1):
                t=tuple(sorted(s+(j,))) if j else s
                if t not in nxt or v<nxt[t]:nxt[t]=v
                v*=p
        A=nxt
    return A,high

def patterns(A,d):
    vec={}
    for j in range(d+1):
        for s,r in A.items():
            t=tuple(sorted(s+(j,))) if j else s
            vec.setdefault(t,[]).append((j,r))
    return list(vec.values())

def formal(z,d,C):
    powers=[z**j for j in range(d+1)]
    return sum(min(powers[j]*r for j,r in group) for group in C)

def test(M):
    spf=[0]*(M+1)
    for p in range(2,isqrt(M)+1):
        if not spf[p]:
            for j in range(p*p,M+1,p):spf[j]=p
    sieve=primes(10*M+100)
    assert len(sieve)>2*M
    hits=set();qc=0;cac=0
    for m in range(1,M+1):
        A,d=signature_minima(m,spf)
        S=sum(A.values())
        assert S<len(sieve)
        for e in range(1,d+1):
            C=patterns(A,e)
            lo,hi=2,S
            while lo<=hi:
                z=(lo+hi)//2
                cmp=formal(z,e,C)-2*m*z**e
                if cmp>0:lo=z+1
                elif cmp<0:hi=z-1
                else:
                    if sieve[z] and m%z:hits.add((m,z,e))
                    break
            cac+=1
        # For b>d, the top signature layer contributes q**b*S by itself.
        # The empty signature adds 1, so S>=2*m makes equality impossible.
        if S>=2*m:continue
        C=patterns(A,d)
        bound=min(S,(2*m-1)//(2*m-S))
        for q in range(2,bound+1):
            if not sieve[q] or m%q==0:continue
            E=formal(q,d,C)
            qc+=1
            if E%(q**(d+1)):continue
            num=q**(d+1)*S-(q-1)*E
            den=q*S-2*m*(q-1)
            assert den>0
            B,r=divmod(num,den)
            if r or B<1:continue
            k=0
            while B%q==0:
                B//=q;k+=1
            if B==1 and k>d:hits.add((m,q,k))
    print(M,'prefix-exponent cases',cac,'tail prime cases',qc,'hits',sorted(hits),flush=True)
if __name__=='__main__':test(int(argv[1]))
