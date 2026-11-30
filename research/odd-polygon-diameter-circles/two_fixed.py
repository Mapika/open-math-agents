"""Test two fixed primary projections and one arbitrary prime-power conductor."""
from argparse import ArgumentParser
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations, permutations, product
from multiprocessing import Pool
from pathlib import Path
from subprocess import check_call
from tempfile import TemporaryDirectory

from quinary_seven import load_library
import mixed_interior as characters
from support_bound import residual

terms = tuple(residual().items())
moves = [tuple(2*i+(j^f) for i,f in zip(order,flips) for j in range(2))
         for order in permutations(range(3)) for flips in product(range(2),repeat=3)]


def transformed(y, move, prime):
    shifted = [(y[j]-y[move[0]]) % prime for j in move]
    unit = pow(next(s for s in shifted if s), -1, prime)
    return tuple(s*unit % prime for s in shifted)


def representatives(prime, group):
    directions = [(0,)*(i+1)+(1,)+tail for i in range(5)
                  for tail in product(range(prime),repeat=4-i)]
    seen = set()
    for y in directions:
        if y not in seen:
            yield y
            seen.update(transformed(y, m, prime) for m in group)
    assert len(seen) == len(directions)


@lru_cache(maxsize=5000)
def residues(y, prime):
    return tuple(sum(i*j for i,j in zip(v,y)) % prime for v,_ in terms)


def equations(case):
    p,q,ell,y,z = case
    pairs = tuple(zip(residues(y,p),residues(z,q)))
    totals = [[0]*q for i in range(p)]
    for (i,j),(_,c) in zip(pairs,terms):
        totals[i][j] += c
    if any((totals[i][j]+totals[0][0]-totals[i][0]-totals[0][j]) % ell
           for i in range(1,p) for j in range(1,q)):
        return 0

    if (p,q,ell)==(5,7,3):
        # The missing lane makes every lane vanish over the other two fields.
        fixed_classes = len(set(zip(y,z)))
        if (len(set(z))==fixed_classes and len({i for i,j in pairs})<p or
                len(set(y))==fixed_classes and len({j for i,j in pairs})<q):
            return 2
        if y==z and set(y)=={0,1}:
            # Fixed phases are one common primitive 35th root to these powers.
            degrees = [sum(i*j for i,j in zip(m,y)) for m,c in terms]
            assert max(degrees)-min(degrees)<24
            return 3

    bins = defaultdict(list)
    for ij,(v,c) in zip(pairs,terms):
        bins[ij].append((v[1:],c))
    def cost(pair):
        a,b = pair
        return ((p-1)*sum(len(bins[a,j]) for j in range(q)) +
                (q-1)*sum(len(bins[i,b]) for i in range(p)) +
                (p-1)*(q-1)*len(bins[a,b]))
    a,b = min(product(range(p),range(q)),key=cost)
    sums = []
    for i,j in product(range(p),range(q)):
        if i!=a and j!=b:
            f = bins[i,j]+bins[a,b]+[(v,-c) for v,c in bins[a,j]+bins[i,b]]
            if f:
                sums.append(f)
    distinct = [tuple(int(k==i)-int(k==j) for k in range(1,6))
                for i,j in combinations(range(6),2) if (y[i],z[i])==(y[j],z[j])]
    assert not characters.possible((ell,),sums,distinct), (p,q,ell,y,z)
    if characters.search.cache_info().currsize>2000:
        characters.search.cache_clear()
    return 1


def verify(p,q,ell,workers):
    signed = dict(terms)
    assert len(terms)==657 and all(sum(v)==0 for v,c in terms)
    assert all({tuple(v[i] for i in g):c for v,c in terms}==signed for g in moves)
    rows = []
    for y in representatives(p,moves):
        stabilizer = [g for g in moves if transformed(y,g,p)==y]
        rows.extend((p,q,ell,y,z) for z in representatives(q,stabilizer))
    with TemporaryDirectory() as folder:
        library = Path(folder)/'digits.so'
        check_call(['c++','-std=c++17','-O3','-fPIC','-shared',
                    str(Path(__file__).with_name('quinary_seven.cpp')),'-o',str(library)])
        with Pool(workers,initializer=load_library,initargs=(library,)) as pool:
            checked = Counter(pool.imap_unordered(equations,rows,chunksize=8))
    expected = {15:(2593,188),21:(8481,335),35:(50335,768)}
    total, passed = expected[p*q]
    assert sum(checked.values())==len(rows)==total
    assert total-checked[0]==passed
    print(p,q,ell,total,dict(sorted(checked.items())),flush=True)


if __name__=='__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('fixed',choices=['15','21','35'])
    parser.add_argument('-j',type=int,default=1)
    args = parser.parse_args()
    assert args.j>=1
    verify(*{'15':(3,5,7),'21':(3,7,5),'35':(5,7,3)}[args.fixed],args.j)
