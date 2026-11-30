"""Bound the ternary order of a least counterexample at 3^a p^b.

Requires unchanged scripts shipped with three-seven.md. Run with assertions enabled.
"""
from argparse import ArgumentParser
from collections import defaultdict
from functools import cache
from itertools import combinations
from math import gcd
from multiprocessing import Pool
from pathlib import Path
from subprocess import check_call, check_output
from tempfile import TemporaryDirectory

from ternary_axis import initial, polynomial
from three_seven import write


def normalize_equation(terms):
    terms = [(v,c) for v,c in terms if c]
    if not terms:
        return ()
    anchor, first = min(terms)
    content = gcd(*(c for v,c in terms)) * (1 if first>0 else -1)
    return tuple(sorted((tuple(a-b for a,b in zip(v,anchor)), c//content) for v,c in terms))


def system(equations, inequalities):
    polys = {normalize_equation(terms) for terms in equations}
    polys.discard(())
    pairs = {min(v,tuple(-t for t in v)) for v in inequalities}
    return tuple(sorted(polys,key=lambda f:(len(f),f))),tuple(sorted(pairs))


def from_row(q, y):
    lanes = [[] for _ in range(q)]
    for v,c in polynomial().items():
        exponent = sum(a*b for a,b in zip(v,y))%q
        lanes[exponent].append((v[1:],c))
    equations = []
    for j in range(q//3):
        three = lanes[j::q//3]
        anchor = min(range(3),key=lambda i:len(three[i]))
        for i in range(3):
            if i!=anchor:
                equations.append(three[i]+[(v,-c) for v,c in three[anchor]])
    inequalities = [tuple(int(k==i)-int(k==j) for k in range(1,6))
                    for i,j in combinations(range(6),2) if y[i]==y[j]]
    return system(equations,inequalities)


@cache
def prime_factors(n):
    assert n>0
    p, factors = 2,set()
    while p*p<=n:
        while n%p==0:
            factors.add(p)
            n//=p
        p+=1
    if n>1:
        factors.add(n)
    return frozenset(factors)


def bezout(a,b):
    if b==0:
        return abs(a),1 if a>0 else -1,0
    g,x,y = bezout(b,a%b)
    return g,y,x-(a//b)*y


def quotient(equations, inequalities, delta):
    # Use an integral automorphism sending delta to plus or minus gcd(delta)*e0.
    a, operations = delta[0],[]
    for j,b in enumerate(delta[1:],1):
        if b:
            g,x,y = bezout(a,b)
            operations.append((j,x,y,-b//g,a//g))
            a=g

    def image(v):
        t = list(v)
        for j,x,y,u,s in operations:
            t[0],t[j] = x*t[0]+y*t[j],u*t[0]+s*t[j]
        return tuple(t[1:])

    projected = []
    for polynomial_terms in equations:
        combined = defaultdict(int)
        for v,c in polynomial_terms:
            combined[image(v)]+=c
        projected.append(combined.items())
    return system(projected,[image(v) for v in inequalities])


@cache
def candidates(equations, inequalities, lower):
    # Return a superset of still possible primes >= lower, or None if unknown.
    if any(not any(v) for v in inequalities) or any(len(f)==1 for f in equations):
        return frozenset()
    if not equations:
        return None
    total_gcd = gcd(*(sum(c for v,c in f) for f in equations))
    if total_gcd:
        return frozenset(p for p in prime_factors(total_gcd) if p>=lower)
    if not inequalities:
        return None
    choices=None
    for f in equations:
        pos=[(v,c) for v,c in f if c>0]
        neg=[(v,c) for v,c in f if c<0]
        assert pos and neg
        if len(neg)>len(pos):
            pos,neg=neg,pos
        if len(neg)>=lower or (choices and len(neg)>=len(choices)):
            continue
        x=max(pos,key=lambda item:abs(item[1]))[0]
        choices=[tuple(a-b for a,b in zip(x,v)) for v,c in neg]
    if choices is None:
        return None
    exceptions=set()
    for delta in choices:
        exceptions.update(p for p in prime_factors(gcd(*delta)) if p>=lower)
        child=candidates(*quotient(equations,inequalities,delta),lower)
        if child is None:
            return None
        exceptions.update(child)
    return frozenset(exceptions)


def certify_row(case):
    q,y=case
    eqs,ne=from_row(q,y)
    low=37 if q==27 else 7
    result=candidates(eqs,ne,low)
    assert result is not None, case
    assert all(p<97 for p in result) if q==27 else not result, (case,result)
    if candidates.cache_info().currsize>20000:
        candidates.cache_clear()
    return q,result


def main(workers):
    folder=Path(__file__).resolve().parent
    with TemporaryDirectory() as tmp_dir:
        tmp=Path(tmp_dir)
        for name in ('ternary_axis','ternary_totals'):
            check_call(['c++','-std=c++17','-O3',str(folder/(name+'.cpp')),'-o',str(tmp/name)])
        parents,terms=tmp/'start',tmp/'terms'
        write(parents,initial())
        write(terms,[(*v[1:],c) for v,c in polynomial().items()])
        cases=[]
        for q, expected in [(9,(320,54,310,10)),(27,(25110,519,8169,403)),
                            (81,(661689,3612,1239,8683)),(243,(100359,5481,0,7398))]:
            exact,higher,count=tmp/'exact',tmp/('higher'+str(q)),tmp/'count'
            actual=tuple(map(int,check_output([tmp/'ternary_axis',str(q),terms,parents,exact,higher]).split()))
            assert actual==expected
            check_call([tmp/'ternary_totals',str(q),terms,parents,exact,count])
            assert tuple(map(int,count.read_text().split()))==actual[:2]
            if q>=27:
                cases.extend((q,tuple(map(int,line.split()))) for line in exact.read_text().splitlines())
            parents=higher
        assert not parents.read_text()
    possible=defaultdict(set)
    counts=defaultdict(int)
    with Pool(workers) as pool:
        for q,primes in pool.imap_unordered(certify_row,cases,chunksize=1):
            possible[q].update(primes)
            counts[q]+=1
    for q,n in [(27,519),(81,3612),(243,5481)]:
        assert counts[q]==n
        print(q,n,sorted(possible[q]),flush=True)


if __name__=='__main__':
    parser=ArgumentParser()
    parser.add_argument('-j',type=int,default=1)
    args=parser.parse_args()
    assert args.j>=1
    main(args.j)
