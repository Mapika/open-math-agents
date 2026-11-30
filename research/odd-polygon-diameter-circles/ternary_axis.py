"""Certify Shannon's off-vertex intersections for all orders 3^a 5^b >= 3.

Use Python 3.9+, python-flint, a C++17 compiler, and the two signed helper
files small_powers.py and support_bound.py. Default is one worker.
"""
from argparse import ArgumentParser
from collections import defaultdict
from functools import lru_cache
from itertools import combinations, permutations, product
from multiprocessing import Pool
from pathlib import Path
from subprocess import check_call, check_output
from tempfile import TemporaryDirectory

from small_powers import possible, test
from support_bound import residual


@lru_cache(None)
def polynomial():
    f = residual()
    assert len(f) == 657 and all(sum(v) == 0 for v in f)
    return f


def normalize(labels):
    v = [(x - labels[0]) % 9 for x in labels]
    scalar = pow(next(x for x in v if x % 3), -1, 9)
    return tuple(x * scalar % 9 for x in v)


def initial():
    f = polynomial()
    actions = [
        tuple(2*i+(j^flip) for i, flip in zip(order, flips) for j in (0, 1))
        for order in permutations(range(3))
        for flips in product(range(2), repeat=3)
    ]
    assert all(f[tuple(v[i] for i in a)] == c for a in actions for v, c in f.items())
    remaining = {normalize((0,)+v) for v in product(range(9),repeat=5)
                 if any(x % 3 for x in v)}
    assert len(remaining) == (9**5 - 3**5)//6 == 9801
    reps = []
    for y in sorted(remaining):
        if y in remaining:
            orbit = {normalize(tuple(y[i] for i in a)) for a in actions}
            assert orbit <= remaining
            reps.append(y)
            remaining.difference_update(orbit)
    assert not remaining and len(reps) == 320
    return reps


def check_exact(case):
    q, y = case
    bins = defaultdict(list)
    for v, c in polynomial().items():
        bins[sum(j*m for j, m in zip(v, y)) % q].append((v[1:], c))
    equations = []
    step = q//3
    for j in range(step):
        lanes = [bins.get(j + i*step, []) for i in range(3)]
        anchor = min(range(3),key=lambda i: len(lanes[i]))
        for i in range(3):
            if i != anchor and (lanes[i] or lanes[anchor]):
                equations.append(lanes[i] + [(v,-c) for v,c in lanes[anchor]])
    unequal = [
        tuple(int(k==i)-int(k==j) for k in range(1,6))
        for i,j in combinations(range(6),2) if y[i]==y[j]
    ]
    assert not test(5, equations, unequal), ("unresolved exact order",q,y)
    if possible.cache_info().currsize > 15000:
        possible.cache_clear()
    return 1


def main(workers):
    expected = {9:(320,54,310,10), 27:(25110,519,8169,403),
                81:(661689,3612,1239,8683), 243:(100359,5481,0,7398)}
    with TemporaryDirectory() as tmp:
        tmp = Path(tmp)
        terms = tmp/'terms'
        terms.write_text(''.join(' '.join(map(str,(*v[1:],c)))+'\n'
                                 for v,c in polynomial().items()))
        parents = tmp/'start'
        parents.write_text(''.join(' '.join(map(str,y))+'\n' for y in initial()))
        exe = tmp/'axis'
        check_call(['c++','-O3','-std=c++17',str(Path(__file__).with_suffix('.cpp')),'-o',str(exe)])
        with Pool(workers) as pool:
            for q, counts in expected.items():
                higher = tmp/('higher'+str(q))
                exact = tmp/'exact'
                answer = tuple(map(int,check_output([exe,str(q),terms,parents,exact,higher]).split()))
                assert answer == counts
                candidates = [(q,tuple(map(int,line.split()))) for line in exact.read_text().splitlines()]
                assert len(candidates)==sum(pool.imap_unordered(check_exact,candidates,chunksize=8))==answer[1]
                print('q',q,'examined / exact excluded / continued / shift witnesses',*answer,flush=True)
                parents = higher
        assert not parents.read_text()
        print('Every ternary exponent has been excluded, for all five-primary conductors.')


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('-j',type=int,default=1,help='workers for independent exact-order checks')
    args = parser.parse_args()
    assert args.j >= 1
    main(args.j)
