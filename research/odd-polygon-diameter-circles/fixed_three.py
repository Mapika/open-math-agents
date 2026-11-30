"""Verify all orders 3 times an arbitrary five-power and seven-power."""
from argparse import ArgumentParser
from collections import defaultdict
from functools import lru_cache
from itertools import combinations
from multiprocessing import Pool
from pathlib import Path
from subprocess import check_call, check_output
from tempfile import TemporaryDirectory

from two_fixed import moves, representatives, transformed, terms
from quinary_seven import load_library
import mixed_interior as characters


@lru_cache(maxsize=2000)
def residues(y, q):
    return tuple(sum(i*j for i,j in zip(y,v))%q for v,c in terms)


def verify_exact(case):
    q,row = case
    y,z = (0,)+row[:5],(0,)+row[5:]
    step=q//5
    bins=defaultdict(list)
    for i,j,(v,c) in zip(residues(y,3),residues(z,q),terms):
        bins[j%step,i,j//step].append((v[1:],c))
    equations=[]
    for r in range(step):
        B=[[bins[r,i,j] for j in range(5)] for i in range(3)]
        def cost(pair):
            a,b=pair
            return 2*sum(map(len,B[a]))+4*sum(len(row[b]) for row in B)+8*len(B[a][b])
        a,b=min(((i,j) for i in range(3) for j in range(5)),key=cost)
        for i in range(3):
            for j in range(5):
                if i!=a and j!=b:
                    f=B[i][j]+B[a][b]+[(v,-c) for v,c in B[i][b]+B[a][j]]
                    if f:
                        equations.append(f)
    distinct=[tuple(int(k==i)-int(k==j) for k in range(1,6))
              for i,j in combinations(range(6),2) if (y[i],z[i])==(y[j],z[j])]
    assert not characters.possible((7,),equations,distinct),(q,y,z)
    if characters.search.cache_info().currsize>2000:
        characters.search.cache_clear()
    return 1


def write(path,rows):
    path.write_text(''.join(' '.join(map(str,row))+'\n' for row in rows))


def run(workers):
    source=Path(__file__).resolve().parent
    with TemporaryDirectory() as tmp:
        work=Path(tmp)
        lib=work/'quinary.so'
        check_call(['c++','-O3','-std=c++17','-shared','-fPIC',str(source/'quinary_seven.cpp'),'-o',str(lib)])
        project=work/'project'
        check_call(['c++','-O3','-std=c++17',str(source/'fixed_three.cpp'),'-o',str(project)])
        poly=work/'terms'
        write(poly,((*v[1:],c) for v,c in terms))
        parents=work/'first'
        write(parents,((*y[1:],*z[1:]) for y in representatives(3,moves)
                       for z in representatives(5,[g for g in moves if transformed(y,g,3)==y])))
        with Pool(workers,initializer=load_library,initargs=(lib,)) as pool:
            for q,expected in [(5,(2593,188,2527)),(25,(1579375,4670,41903)),
                               (125,(26189375,68950,0))]:
                high,exact=work/('high'+str(q)),work/'exact'
                counts=tuple(map(int,check_output([project,str(q),poly,parents,high,exact]).split()))
                assert counts==expected
                jobs=((q,tuple(map(int,row.split()))) for row in exact.read_text().splitlines())
                assert sum(pool.imap_unordered(verify_exact,jobs,chunksize=3))==counts[1]
                print(q,counts,flush=True)
                parents=high
        assert not parents.read_text()


if __name__=='__main__':
    parser=ArgumentParser(description=__doc__)
    parser.add_argument('-j',type=int,default=1)
    args=parser.parse_args()
    assert args.j>=1
    run(args.j)
