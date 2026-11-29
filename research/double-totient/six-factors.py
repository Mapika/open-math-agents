"""Certify all solutions of 6*phi(v)=5*v-1 with at most six distinct prime factors."""
from bisect import bisect_left
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
from itertools import product
from math import gcd, isqrt, prod
from subprocess import check_output
import sys

limit = 1
primes = []
def prime_interval(lo, hi):
    global limit, primes
    if hi > limit:
        limit = max(hi, 2*limit, 1000)
        flags = bytearray([1])*(limit+1)
        flags[:2] = bytes(2)
        for p in range(2, isqrt(limit)+1):
            if flags[p]:
                flags[p*p::p] = bytes((limit-p*p)//p+1)
        primes = [p for p in range(2, limit+1) if flags[p]]
    return primes[bisect_left(primes,lo):bisect_left(primes,hi)]

def terminals(u, b, low, left):
    a = b - 5*u
    if a <= 0 or gcd(b,5*u) != 1:
        return
    if left == 2:
        d = b*b-a*(b+1)
        if d > 0 and max(low,b//a+1) <= (b+isqrt(d))//a:
            yield u,b,low,d
        return
    for p in prime_interval(low,(left*b+a-1)//a):
        if gcd(p,b)==1 and gcd(p-1,5*u)==1:
            yield from terminals(u*p,b*(p-1),p+1,left-1)

def factors(ns):
    text = check_output(['factor'],input=''.join(f'{n}\n' for n in ns),text=True)
    for n,line in zip(ns,text.splitlines(),strict=True):
        val, rest = line.split(':')
        fs = list(map(int,rest.split()))
        assert int(val)==n and all(p>=2 for p in fs) and prod(fs)==n
        yield fs

def scan(rows):
    points=[]
    used=set()
    for (u,b,low,d), fs in zip(rows,factors([r[3] for r in rows]),strict=True):
        used.update(fs)
        a=b-5*u
        for powers in product(*[[p**i for i in range(k+1)] for p,k in Counter(fs).items()]):
            j=prod(powers)
            if j>=d//j or (j+b)%a:continue
            s=(j+b)//a
            if s<low:continue
            t,rem=divmod(d//j+b,a)
            if not rem:points.append((u,s,t))
    return points,used

def certify(reported):
    # Batch the recursive p-1 factorizations; factor is only a source of certificates.
    pending={p for p in reported if p>10000}
    table={}
    while pending:
        batch=sorted(pending)
        pending=set()
        for z in range(0,len(batch),1000):
            part=batch[z:z+1000]
            for p,fs in zip(part,factors([p-1 for p in part]),strict=True):
                table[p]=set(fs)
                pending.update(q for q in fs if q>10000 and q not in table)
        pending-=table.keys()
    for p in sorted(reported | set(table) | {q for qs in table.values() for q in qs}):
        if p<=10000:
            assert p>=2 and all(p%d for d in range(2,isqrt(p)+1))
        else:
            for q in table[p]:
                for w in range(2,p):
                    if gcd(pow(w,(p-1)//q,p)-1,p)==1:
                        assert pow(w,p-1,p)==1
                        break
                else:
                    raise ValueError(f'No prime certificate for {p}')

def main():
    assert 6*(5-1)==5*5-1
    reported=set()
    jobs=int(sys.argv[1]) if len(sys.argv)>1 else 4
    with ProcessPoolExecutor(jobs) as pool:
        for k in range(2,7):
            rows=list(terminals(1,6,5,k))
            points=[]
            for add,used in pool.map(scan,(rows[i:i+400] for i in range(0,len(rows),400))):
                points.extend(add);reported.update(used)
            for u,s,t in points:
                # A nontrivial divisor of either endpoint suffices for rejection.
                fs=next(factors([s]))
                if len(fs)==1:
                    fs=next(factors([t]))
                assert len(fs)>1
            print(f'{k} factors: {len(rows)} terminal prefixes, {len(points)} integer pairs, 0 prime pairs',flush=True)
    certify(reported)
    print('All divisor factorizations certified; only v=5.')
if __name__=='__main__':
    main()
