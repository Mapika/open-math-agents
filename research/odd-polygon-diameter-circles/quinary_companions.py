"""Shannon six-endpoint check for every order 5^a p^b, p an odd prime.
Run with Python >=3.9, C++17 (GCC or Clang), the companion source and assertions enabled.
"""
from argparse import ArgumentParser
from collections import Counter
from ctypes import CDLL, POINTER, c_char_p, c_int
from functools import cache
from itertools import combinations
from multiprocessing import Pool
from os import fsencode
from pathlib import Path
from subprocess import check_call, check_output
from tempfile import TemporaryDirectory

import mixed_interior
import quinary_seven
from mixed_five_endpoints import canonical, dot, forced, measure, split, subtract
from support_bound import residual


SOURCE = Path(__file__).resolve().parent
SUPPORT = residual()


def start_worker(directory):
    global work, forms
    work = Path(directory)
    forms = CDLL(str(work/'forms.so'))
    forms.screens.argtypes = ([c_int]*3 + [POINTER(c_int)]*4 + [c_int, POINTER(c_int), c_int])
    forms.screens.restype = POINTER(c_int)


def possible(p, polys, comparisons, old=None):
    if any(not mixed_interior.scalar(f,p) for f in polys if f):
        return False
    state = canonical(polys,comparisons)
    if isinstance(state,bool):
        return state
    if old is not None:
        assert measure(*state) < old
    return search(p,*state)


@cache
def search(p, polys, comparisons):
    polys = sorted(polys,key=len)
    r = len(polys[0][0][0])
    equalities = forced(polys)
    if any(e in equalities or tuple(-x for x in e) in equalities for e in comparisons):
        return False
    offsets = [0]
    for f in polys:
        assert sum(abs(c) for v,c in f)<10**6
        offsets.append(offsets[-1]+len(f))
    assert 1<=r<=5 and offsets[-1]<10**6
    def integers(seq):
        xs = tuple(seq)
        assert all(-2**30<x<2**30 for x in xs)
        return mixed_interior.int_array(xs)
    def flattened(rows):
        return integers(x for row in rows for x in row)
    data = forms.screens(p,r,len(polys),integers(offsets),
                         flattened(v for f in polys for v,c in f),
                         integers(c for f in polys for v,c in f),
                         flattened(equalities),len(equalities),
                         flattened(comparisons),len(comparisons))
    higher = []
    for i in range(data[0]):
        mask = data[1+(r+1)*i]
        if mask & 1:
            return True
        assert mask==2
        higher.append(tuple(data[2+(r+1)*i+j] for j in range(r)))
    old = measure(polys,comparisons)
    return any(possible(p,[b for f in polys for b in split(f,u,p) if b],
                         [e for e in comparisons if dot(e,u)%p==0],old)
               for u in higher)


def check_row(job):
    q, index, y = job
    report = check_output([work/f'flat{q}',str(index),work/f'rows{q}',work/'terms'],text=True)
    final = report.splitlines()[-1].split()
    assert final[0]=='remaining'
    primes = tuple(map(int,final[1:]))
    assert len(primes)==len(set(primes)) and all(11<=p<347 for p in primes)
    if primes:
        bins = [[] for _ in range(q)]
        for m,c in SUPPORT.items():
            bins[dot(m,y)%q].append((m[1:],c))
        polys = [f for r in range(q//5) for f in subtract(bins[r::q//5])]
        comparisons = [tuple(int(k==i)-int(k==j) for k in range(1,6))
                       for i,j in combinations(range(6),2) if y[i]==y[j]]
        for p in primes:
            assert not possible(p,polys,comparisons), (q,index,p,y)
        search.cache_clear()
    return q,primes


def verify(jobs):
    with TemporaryDirectory() as directory:
        wd = Path(directory)
        for q in (5,25):
            check_call(['c++','-O3','-std=c++17',f'-DQUINARY_ORDER={q}',
                        str(SOURCE/'auxiliary_flats.cpp'),'-o',str(wd/f'flat{q}')])
        for src, dst in [('quinary_cutoff.cpp','cutoff.so'),('auxiliary_forms.cpp','forms.so')]:
            check_call(['c++','-O3','-std=c++17','-shared','-fPIC',str(SOURCE/src),'-o',str(wd/dst)])
        dll=CDLL(str(wd/'cutoff.so'))
        dll.project.argtypes=[c_int,c_char_p,c_char_p,c_char_p,c_char_p,POINTER(c_int)]
        dll.project.restype=None
        quinary_seven.polynomial=SUPPORT
        quinary_seven.write_rows(wd/'terms',[(*m[1:],c) for m,c in SUPPORT.items()])
        parents=wd/'parents'
        quinary_seven.write_rows(parents,quinary_seven.initial())
        rows=[]
        for q,expected in ((5,(41,16,39,2)),(25,(24375,598,10197,396))):
            exact,higher=wd/f'rows{q}',wd/f'high{q}'
            answer=(c_int*4)()
            dll.project(q,*(fsencode(f) for f in (wd/'terms',parents,exact,higher)),answer)
            assert tuple(answer)==expected
            labels=[tuple(map(int,line.split())) for line in exact.read_text().splitlines()]
            assert len(labels)==expected[1]
            rows.extend((q,i,y) for i,y in enumerate(labels))
            parents=higher
        status,exceptions=Counter(),Counter()
        with Pool(jobs,initializer=start_worker,initargs=(directory,)) as pool:
            for q,ps in pool.imap_unordered(check_row,rows,chunksize=1):
                status[q]+=1
                exceptions.update((q,p) for p in ps)
        assert status=={5:16,25:598}
        print('Rows',sorted(status.items()))
        print('Fixed-prime system checks',sorted(exceptions.items()))
        print('All auxiliary primes from 11 through 337 excluded.')

if __name__=='__main__':
    parser=ArgumentParser()
    parser.add_argument('-j',type=int,default=1)
    options=parser.parse_args()
    assert __debug__ and options.j>=1
    verify(options.j)
