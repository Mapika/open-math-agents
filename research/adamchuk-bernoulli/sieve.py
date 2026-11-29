"""Check Morishima's diagonal pairs using Buhler and Harvey's archived half sums."""
import gzip
import hashlib
import sys
from math import isqrt

def main(path):
    rows = pairs = 0
    md5 = hashlib.md5()
    limit = 39*2**22
    covered = bytearray(limit+1)
    duplicates = 0
    last = 0
    candidates = []
    with gzip.open(path, 'rb') as data:
        for row in data:
            md5.update(row)
            fields = row.split(b';',1)[0].decode().split()
            if not fields:
                continue
            p = int(fields[0])
            duplicates += int(covered[p])
            covered[p] = 1
            last = max(last,p)
            rows += 1
            for field in fields[1:]:
                l, records = field.split(':')
                l = int(l)
                _, s, t = map(int, records.split(','))
                assert 2 < l < p-1 and l%2 == 0
                pairs += 1
                if ((1-l)*s+l*t)%p == 0:
                    candidates.append((p,l))
    assert md5.hexdigest() == 'a9b0eb7c97a5e9d2163936ea145d70a6'
    primes = bytearray([1])*(limit+1)
    primes[:2]=b'\0\0'
    for q in range(2,isqrt(limit)+1):
        if primes[q]:
            primes[q*q::q]=bytes((limit-q*q)//q+1)
    assert all(expected >= actual for expected,actual in zip(primes,covered))
    absent=[p for p in range(limit+1) if primes[p] and not covered[p]]
    groups = []
    first = last_absent = 0
    for p in range(limit+1):
        if not primes[p]:
            continue
        if not covered[p]:
            if not first:
                first = p
            last_absent = p
        elif first:
            groups.append((first,last_absent))
            first = 0
    if first:
        groups.append((first,last_absent))
    print('absent primes',len(absent),'missing prime intervals',groups,flush=True)
    print('archive rows',rows,'unique primes',sum(covered),'repeated prime rows',duplicates,'irregular records',pairs,'largest prime',last,flush=True)
    print('direct checks', candidates,flush=True)
    for p,l in sorted(set(candidates)):
        h=p*l
        mod=p**4
        a=sum(pow(i,h,mod) for i in range(1,p))%mod
        print(p,l,'sum modulo p^4',a,'sum/p^3 mod p',a//p**3,flush=True)
        assert a%p**3==0 and a
if __name__=='__main__':
    main(sys.argv[1])
