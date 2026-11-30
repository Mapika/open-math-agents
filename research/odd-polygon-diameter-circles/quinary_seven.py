"""Six distinct endpoints at all orders with prime divisors 5 and 7.

Requires the signed mixed_interior.py with its Python dependencies, a C++17
compiler, and a Unix host with 32-bit C integers. Run with assertions enabled.
"""
from argparse import ArgumentParser
from ctypes import CDLL, POINTER, c_char_p, c_int
from itertools import combinations, permutations, product
from multiprocessing import Pool
from os import fsencode
from pathlib import Path
from subprocess import check_call
from tempfile import TemporaryDirectory

import mixed_interior as characters
from mixed_five_endpoints import dot, subtract
from support_bound import residual


def load_library(filename):
    global polynomial
    polynomial = residual()
    library = CDLL(str(filename))
    library.project.argtypes = [c_int, c_char_p, c_char_p, c_char_p, c_char_p, POINTER(c_int)]
    library.project.restype = None
    library.screen.argtypes = ([c_int] * 4 + [POINTER(c_int)] * 4 + [c_int, POINTER(c_int), c_int, POINTER(c_int)])
    library.screen.restype = None
    characters.library = library


def initial():
    moves = [tuple(2*i+(j^w) for i,w in zip(g,swaps) for j in (0,1))
             for g in permutations(range(3)) for swaps in product(range(2),repeat=3)]
    assert len(polynomial)==657 and all(sum(v)==0 for v in polynomial)
    assert all({tuple(v[i] for i in g):c for v,c in polynomial.items()}==polynomial for g in moves)

    def normalize(labels):
        v = tuple((i-labels[0]) % 5 for i in labels)
        unit = pow(next(i for i in v if i), -1, 5)
        return tuple(i*unit % 5 for i in v)

    directions = [(0,)*(i+1)+(1,)+tail for i in range(5)
                  for tail in product(range(5),repeat=4-i)]
    representatives = {min(normalize([v[i] for i in g]) for g in moves) for v in directions}
    assert len(directions)==781 and len(representatives)==41
    return sorted(representatives)


def exact(case):
    q,y = case
    bins = [[] for _ in range(q)]
    for m,c in polynomial.items():
        bins[dot(m,y) % q].append((m[1:],c))
    step = q//5
    sums = [f for i in range(step) for f in subtract(bins[i::step])]
    distinct = [tuple(int(k==i)-int(k==j) for k in range(1,6))
                for i,j in combinations(range(6),2) if y[i]==y[j]]
    assert not characters.possible((7,),sums,distinct), (q,y)
    if characters.search.cache_info().currsize>3500:
        characters.search.cache_clear()
    return 1


def write_rows(path, rows):
    path.write_text(''.join(' '.join(map(str,row))+'\n' for row in rows))


def verify(workers):
    levels = {5:(41,16,39,2),25:(24375,598,10197,396),
              125:(6373125,11935,17,26616),625:(10625,25,0,25)}
    with TemporaryDirectory() as directory:
        work = Path(directory)
        lib = work/'quinary.so'
        check_call(['c++','-std=c++17','-O3','-fPIC','-shared',
                    str(Path(__file__).with_suffix('.cpp')),'-o',str(lib)])
        load_library(lib)
        terms = work/'terms'
        write_rows(terms, [(*m[1:],c) for m,c in polynomial.items()])
        parents = work/'first'
        write_rows(parents, initial())
        with Pool(workers, initializer=load_library, initargs=(lib,)) as pool:
            for q,expected in levels.items():
                terminal = work/'terminal'
                higher = work/f'higher{q}'
                out = (c_int*4)()
                characters.library.project(q,*(fsencode(path) for path in (terms,parents,terminal,higher)),out)
                assert tuple(out)==expected
                cases = [(q,tuple(map(int,s.split()))) for s in terminal.read_text().splitlines()]
                assert len(cases)==sum(pool.imap_unordered(exact,cases,chunksize=1))==out[1]
                print(q,tuple(out),flush=True)
                parents = higher
        assert parents.read_text()==''
        print('All 12,574 exact projections excluded. No higher order remains.')


if __name__=='__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('-j',type=int,default=1)
    workers = parser.parse_args().j
    assert workers>=1
    verify(workers)
