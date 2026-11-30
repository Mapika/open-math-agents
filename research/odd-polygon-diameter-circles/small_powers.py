"""Certify the six-endpoint sector for all powers of three and five.
Run python3 small_powers.py with python-flint and a C++17 compiler.
"""
from collections import defaultdict
from functools import lru_cache
from itertools import combinations, permutations, product
from math import gcd
from pathlib import Path
import subprocess
import tempfile

from flint import fmpz_mat
from support_bound import residual


def dot(v, w):
    return sum(a*b for a,b in zip(v,w))


def directions(rank, p):
    for i in range(rank):
        for tail in product(range(p),repeat=rank-i-1):
            yield (0,)*i+(1,)+tail


def split(poly, vector, order):
    bins = defaultdict(list)
    for v,c in poly:
        bins[dot(v,vector)%order].append((v,c))
    return bins


def translated(poly):
    anchor, first = min(poly)
    content = gcd(*(c for _,c in poly)) * (1 if first > 0 else -1)
    return tuple(sorted((tuple(x-y for x,y in zip(v,anchor)), c//content) for v,c in poly))


def coordinates(vectors):
    """Exact basis of the generated row lattice, including its integral index."""
    rows = sorted(vectors)
    H = fmpz_mat(rows).hnf()
    basis = []
    for i in range(H.nrows()):
        row = tuple(int(H[i,j]) for j in range(H.ncols()))
        if any(row):
            basis.append((row,next(j for j,x in enumerate(row) if x)))
    result = {}
    for v in vectors:
        rem = v
        coeff = []
        for b,j in basis:
            n,r = divmod(rem[j],b[j])
            assert r == 0
            rem = tuple(x-n*y for x,y in zip(rem,b))
            coeff.append(n)
        assert not any(rem)
        result[v] = tuple(coeff)
    return result


@lru_cache(None)
def possible(p, sums, comparisons):
    """False certifies impossibility. True retains a possibly extraneous system."""
    if not comparisons and all(sum(c for _,c in f) == 0 for f in sums):
        return True
    rank = len(sums[0][0][0])
    forced = {v for f in sums if sum(c for _,c in f)==0
              and min(sum(c>0 for _,c in f),sum(c<0 for _,c in f))==1 for v,_ in f}
    if any(e in forced or tuple(-x for x in e) in forced for e in comparisons):
        return False
    oldsize = measure(sums,comparisons)
    for form in directions(rank,p):
        if any(dot(v,form)%p for v in forced):
            continue
        live = tuple(e for e in comparisons if dot(e,form)%p==0)
        terminal, deeper = not live, True
        children = []
        for f in sums:
            bins = split(f,form,p)
            weights = [sum(c for _,c in bins.get(i,())) for i in range(p)]
            terminal &= len(set(weights))==1
            deeper &= all(c%p==0 for c in weights)
            if not terminal and not deeper:
                break
            children.extend(bins.values())
        if terminal or (deeper and test(p,children,live,oldsize)):
            return True
    return False


def measure(sums, comparisons):
    return sum(len(f)*(len(f)-1)//2 for f in sums)+len(comparisons)


def test(p, pieces, comparisons, previous=None):
    sums = {translated(f) for f in pieces}
    if any(len(f)==1 for f in sums) or any(not any(v) for v in comparisons):
        return False
    coords = coordinates({v for f in sums for v,_ in f}|set(comparisons))
    sums = tuple(sorted(tuple((coords[v],c) for v,c in f) for f in sums))
    comparisons = tuple(sorted({max(coords[e],tuple(-a for a in coords[e])) for e in comparisons}))
    assert previous is None or measure(sums,comparisons)<previous
    return possible(p,sums,comparisons)


def normalized(v,p):
    translated_v = [(x-v[0])%p for x in v]
    unit = pow(next(x for x in translated_v if x),-1,p)
    return tuple(x*unit%p for x in translated_v)


def templates(y,q):
    step = q//3
    return tuple(x%step for x in y),tuple(x//step for x in y)


def run(p, work, exe, F):
    actions = [tuple(2*i+(j^w) for i,w in zip(pi,nu) for j in (0,1))
               for pi in permutations(range(3)) for nu in product(range(2),repeat=3)]
    assert all({tuple(v[i] for i in a):c for v,c in F.items()}==F for a in actions)
    base = set()
    for v in directions(5,p):
        y = (0,)+v
        base.add(min(normalized(tuple(y[i] for i in a),p) for a in actions))
    assert len(base)=={3:13,5:41}[p]
    comparisons = [tuple(int(i==a)-int(i==b) for i in range(1,6)) for a,b in combinations(range(6),2)]
    poly = [(v[1:],c) for v,c in F.items()]

    def lift(q, parents, expected):
        path = work/'parents'
        path.write_text(''.join(' '.join(map(str,y))+'\n' for y in sorted(parents)))
        output = work/'lifts'
        result = subprocess.check_output([str(exe),str(p),str(q),str(work/'terms'),str(path),str(output)],text=True)
        assert tuple(map(int,result.split()))==expected
        print('p =',p,'order',p*q,'tested / zeros / higher candidates',result.strip(),flush=True)
        return [tuple(map(int,s.split())) for s in output.read_text().splitlines()]

    def unresolved(q, parents):
        return [y for y in parents if test(p,split(poly,y[1:],q).values(),
                    [e for e in comparisons if dot(e,y[1:])%q==0])]

    if p==5:
        higher=lift(5,base,(25625,752,880))
        assert not unresolved(25,higher)
        return
    square=lift(3,base,(1053,148,648))
    cube=lift(9,square,(52488,1672,3090))
    left=unresolved(27,cube)
    models={templates(y,27) for y in left}
    assert len(left)==len(models)==8
    for b,t in models:
        assert all(x in (0,1) for x in b)
        low=[dot(v,b) for v in F]
        assert max(low)-min(low)<9
        assert b[next(i for i,x in enumerate(b) if x)]==1
    fourth=lift(27,left,(648,60,162))
    remaining=unresolved(81,fourth)
    assert len(remaining)==8 and {templates(y,81) for y in remaining}==models
    print('order 27 and 81 templates agree:',len(models),flush=True)


if __name__=='__main__':
    F=residual()
    assert len(F)==657 and all(sum(v)==0 for v in F)
    with tempfile.TemporaryDirectory() as directory:
        work=Path(directory)
        (work/'terms').write_text(''.join(' '.join(map(str,(*v,c)))+'\n' for v,c in F.items()))
        exe=work/'digits'
        subprocess.run(['c++','-O3','-std=c++17',str(Path(__file__).with_name('prime_digits.cpp')),'-o',str(exe)],check=True)
        for p in (3,5):
            run(p, work, exe, F)
    print('Both prime-power families verified.')
