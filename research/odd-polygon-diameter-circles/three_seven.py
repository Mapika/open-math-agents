"""Prove simplicity at orders 3^a 7^b using the signed ternary-axis helpers."""
from argparse import ArgumentParser
from itertools import combinations, permutations, product
from pathlib import Path
from multiprocessing import Pool
from subprocess import check_call, check_output
from tempfile import TemporaryDirectory

from small_powers import possible, test
from ternary_axis import initial, polynomial


def cube_reps():
    def normalized(v):
        a = [(x-v[0])%3 for x in v]
        unit = next(x for x in a if x)
        return tuple(i*unit%3 for i in a)

    moves = [tuple(2*i+(j^t) for i,t in zip(order,flips) for j in (0,1))
             for order in permutations(range(3)) for flips in product(range(2),repeat=3)]
    rows = set()
    for i in range(5):
        for tail in product(range(3),repeat=4-i):
            y = (0,)*(i+1) + (1,) + tail
            rows.add(min(normalized([y[j] for j in move]) for move in moves))
    assert len(rows)==13
    return sorted(rows)


def exact(case):
    q,y = case
    lanes = [[] for _ in range(q)]
    for v,c in polynomial().items():
        lanes[sum(a*b for a,b in zip(v,y))%q].append((v[1:],c))
    equations = []
    for i in range(q//3):
        group = lanes[i::q//3]
        anchor = min(range(3),key=lambda j:len(group[j]))
        for j in range(3):
            if j!=anchor and (group[j] or group[anchor]):
                equations.append(group[j]+[(v,-c) for v,c in group[anchor]])
    comparisons = [tuple(int(k==i)-int(k==j) for k in range(1,6))
                   for i,j in combinations(range(6),2) if y[i]==y[j]]
    assert not test(7,equations,comparisons), ("unresolved",q,y)
    if possible.cache_info().currsize>15000:
        possible.cache_clear()
    return 1


def write(path,rows):
    path.write_text(''.join(' '.join(map(str,row))+'\n' for row in rows))


def main(workers):
    folder = Path(__file__).resolve().parent
    with TemporaryDirectory() as tmp:
        tmp = Path(tmp)
        for name in ('ternary_axis','ternary_totals'):
            check_call(['c++','-std=c++17','-O3',str(folder/(name+'.cpp')),'-o',str(tmp/name)])
        parents,terms = tmp/'start',tmp/'terms'
        write(parents,initial())
        write(terms,[(*v[1:],c) for v,c in polynomial().items()])
        cases = [(3,y) for y in cube_reps()]
        for q,expected in [(9,(320,54,310,10)),(27,(25110,519,8169,403)),
                           (81,(661689,3612,1239,8683)),(243,(100359,5481,0,7398))]:
            higher,selected,count = tmp/('higher'+str(q)),tmp/'exact',tmp/'count'
            actual = tuple(map(int,check_output([tmp/'ternary_axis',str(q),terms,parents,selected,higher]).split()))
            assert actual==expected
            check_call([tmp/'ternary_totals',str(q),terms,parents,selected,count])
            assert tuple(map(int,count.read_text().split()))==actual[:2]
            cases.extend((q,tuple(map(int,line.split()))) for line in selected.read_text().splitlines())
            parents = higher
        assert not parents.read_text()
        with Pool(workers) as pool:
            passed = sum(pool.imap_unordered(exact,cases,chunksize=1))
        assert passed==len(cases)==9679
        print("All 13 + 54 + 519 + 3612 + 5481 exact systems excluded at seven-primary orders.")


if __name__=='__main__':
    parser=ArgumentParser()
    parser.add_argument('-j',type=int,default=1)
    args=parser.parse_args()
    assert args.j>=1
    main(args.j)
