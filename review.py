"""Independent validation of the published 10^8 one-sided smoothness search.

Use Python, NumPy, and the two-column-per-side prime table from admissible.cpp.
"""
from argparse import ArgumentParser
from collections import defaultdict
from math import gcd,isqrt,prod
from pathlib import Path
import numpy as np


def sieve(bound):
    flags=np.ones(bound+1,dtype=np.bool_)
    flags[:2]=False
    for p in range(2,isqrt(bound)+1):
        if flags[p]:
            flags[p*p::p]=False
    return np.flatnonzero(flags)[1:]


def verify_list(all_primes,base,allowed,other):
    matches=[]
    for primes in np.array_split(all_primes,24):
        d=np.ones_like(primes)
        for q in other:
            d[(primes-1)%q==0]*=q
        r=np.ones_like(primes)
        b=np.full_like(primes,base)%primes
        while d.any():
            r=np.where((d&1)!=0,r*b%primes,r)
            b=b*b%primes
            d>>=1
        matches.extend(map(int,primes[r==1]))
    assert set(matches)==set(allowed)
    for p,o in allowed.items():
        assert o>0 and (p-1)%o==0 and pow(base,o,p)==1
        primes=[q for q in other if o%q==0]
        assert prod(primes)==o and all(pow(base,o//q,p)!=1 for q in primes)
        assert pow(base,o,p*p)!=1


def subsets(primes):
    products=[1]
    for q in primes:
        products.extend([p*q for p in products])
    return products


def verify_support(active,other,is_u):
    labels=[q for q in other if any(o%q==0 for o in active.values())]
    hits=set()
    tested=set()
    # Enumerate ALL subsets of the primes appearing on opposite-side labels.
    for d in subsets(labels):
        eligible={q for q,o in active.items() if d%o==0}
        needed=prod(q for q in active if any(d%p==0 and o%q==0 for p,o in other.items()))
        if any(needed%q==0 and q not in eligible for q in active):
            continue
        free=sorted(q for q in eligible if needed%q!=0)
        fixed_target=(pow(2,-1,d) if is_u else -1)*pow(needed,-1,d)%d
        left=defaultdict(list)
        for prod_a in subsets(free[::2]):
            left[prod_a%d].append(prod_a)
        for prod_b in subsets(free[1::2]):
            for prod_a in left[fixed_target*pow(prod_b,-1,d)%d]:
                smooth=needed*prod_a*prod_b
                k=smooth*2 if is_u else smooth+1
                if k not in tested:
                    tested.add(k)
                    if pow(2,k,k)==(-2)%k and pow(2,k,k-1)==(-1)%(k-1):
                        hits.add(k)
    assert hits=={2,6,66,73786976294838206466}
    return len(tested),sorted(hits)


if __name__=='__main__':
    parser=ArgumentParser(description=__doc__)
    parser.add_argument('table',type=Path)
    args=parser.parse_args()
    sides={'A':{},'B':{}}
    for line in args.table.read_text().splitlines():
        side,p,o=line.split()
        assert int(p) not in sides[side]
        sides[side][int(p)]=int(o)
    all_primes=sieve(10**8)
    assert len(all_primes)==5761454
    for side,base,tag in [('A',-2,'B'),('B',-4,'A')]:
        verify_list(all_primes,base,sides[side],sides[tag])
        print(side,len(sides[side]),verify_support(sides[side],sides[tag],side=='A'),flush=True)
