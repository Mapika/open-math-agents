"""Uniform quinary conductor bound for Shannon's six-endpoint problem.
Run beside quinary_cutoff.cpp and the signed quinary_seven.py and dependencies.
"""
from argparse import ArgumentParser
from collections import defaultdict
from ctypes import CDLL, POINTER, c_char_p, c_int
from functools import cache
from itertools import combinations
from math import gcd
from multiprocessing import Pool
from os import fsencode
from pathlib import Path
from subprocess import check_call
from tempfile import TemporaryDirectory

import quinary_seven as quinary
from support_bound import residual

support = residual()


def canonical(polys, comparisons):
    sums = set()
    for poly in polys:
        coeffs = defaultdict(int)
        for v,c in poly:
            coeffs[v] += c
        terms = [(v,c) for v,c in coeffs.items() if c]
        if not terms:
            continue
        anchor,first = min(terms)
        g = gcd(*(c for _,c in terms)) * (1 if first>0 else -1)
        sums.add(tuple(sorted((tuple(x-y for x,y in zip(v,anchor)),c//g) for v,c in terms)))
    return tuple(sorted(sums,key=lambda f:(len(f),f))),tuple(sorted(set(comparisons)))


def smooth(n):
    for p in (2,3,5):
        while n%p==0:
            n//=p
    return n==1


def bezout(a,b):
    if not b:
        return abs(a),1 if a>=0 else -1,0
    g,x,y=bezout(b,a%b)
    return g,y,x-(a//b)*y


def quotient(w, P, E):
    """Unimodular changes turn w into (±gcd(w),0,...,0)."""
    a=w[0]
    operations=[]
    for j in range(1,len(w)):
        if w[j]:
            b=w[j]
            g,x,y=bezout(a,b)
            operations.append((j,x,y,-b//g,a//g))
            a=g

    def image(v):
        u=list(v)
        for j,x,y,z,t in operations:
            u[0],u[j]=x*u[0]+y*u[j],z*u[0]+t*u[j]
        return tuple(u[1:])

    assert any(w) and not any(image(w))
    return canonical(([ (image(v),c) for v,c in f ] for f in P),[image(e) for e in E])


@cache
def excludes(P,E):
    if any(not any(e) for e in E) or any(len(f)==1 for f in P):
        return True
    g=gcd(*(sum(c for _,c in f) for f in P))
    if g:
        return smooth(g)
    if not P or not E:
        return False
    choices=None
    for f in P:
        pos=[(v,c) for v,c in f if c>0]
        neg=[(v,c) for v,c in f if c<0]
        if len(neg)>len(pos):
            pos,neg=neg,pos
        if len(neg)>=7 or (choices is not None and len(neg)>=len(choices)):
            continue
        x=max(pos,key=lambda t:abs(t[1]))[0]
        choices=[tuple(a-b for a,b in zip(x,y)) for y,_ in neg]
    if choices is None:
        return False
    for w in choices:
        if not smooth(gcd(*w)) or not excludes(*quotient(w,P,E)):
            return False
    return True


def check_case(case):
    q,y=case
    bins=[[] for _ in range(q)]
    for m,c in support.items():
        bins[sum(a*b for a,b in zip(y,m))%q].append((m[1:],c))
    P=[]
    for s in range(q//5):
        group=bins[s::q//5]
        anchor=min(range(len(group)),key=lambda i:len(group[i]))
        P.extend(g+[(v,-c) for v,c in group[anchor]]
                 for j,g in enumerate(group) if j!=anchor)
    E=[tuple(int(i==k)-int(j==k) for k in range(1,6))
       for i,j in combinations(range(6),2) if y[i]==y[j]]
    assert excludes(*canonical(P,E)), case
    if excludes.cache_info().currsize>10000:
        excludes.cache_clear()
    return 1


def verify(jobs):
    levels=[(5,(41,16,39,2)),(25,(24375,598,10197,396)),
            (125,(6373125,11935,17,26616)),(625,(10625,25,0,25))]
    with TemporaryDirectory() as folder:
        work=Path(folder)
        lib=work/'cutoff.so'
        check_call(['c++','-std=c++17','-O3','-fPIC','-shared',
                    str(Path(__file__).with_suffix('.cpp')),'-o',str(lib)])
        dll=CDLL(str(lib))
        dll.project.argtypes=[c_int,c_char_p,c_char_p,c_char_p,c_char_p,POINTER(c_int)]
        dll.project.restype=None
        terms=work/'terms'
        quinary.write_rows(terms,[(*v[1:],c) for v,c in support.items()])
        quinary.polynomial=support
        parents=work/'start'
        quinary.write_rows(parents,quinary.initial())
        with Pool(jobs) as pool:
            for q,expected in levels:
                selected,higher=work/'selected',work/f'high{q}'
                answer=(c_int*4)()
                dll.project(q,*(fsencode(x) for x in (terms,parents,selected,higher)),answer)
                assert tuple(answer)==expected
                rows=[tuple(map(int,l.split())) for l in selected.read_text().splitlines()]
                assert len(rows)==answer[1]
                if q>25:
                    assert sum(pool.imap_unordered(check_case,((q,y) for y in rows),chunksize=8))==len(rows)
                print(q,tuple(answer),flush=True)
                parents=higher
        assert not parents.read_text()
        print('All 11,960 exact rows above 25 excluded uniformly for primes at least 7.')

if __name__=='__main__':
    parser=ArgumentParser()
    parser.add_argument('-j',type=int,default=1)
    args=parser.parse_args()
    assert args.j>=1
    verify(args.j)
