"""Verify all exponents for polygon orders supported on three, five and seven."""
from argparse import ArgumentParser
from collections import defaultdict
from concurrent.futures import ThreadPoolExecutor
from functools import lru_cache
from itertools import combinations
from multiprocessing import Pool
from pathlib import Path
from shutil import copyfileobj
from subprocess import check_call,check_output
from tempfile import TemporaryDirectory

import mixed_interior as characters
from quinary_seven import load_library
from two_fixed import moves,representatives,terms,transformed


@lru_cache(maxsize=1500)
def residues(labels,order):
    return tuple(sum(i*j for i,j in zip(m[1:],labels))%order for m,c in terms)


def terminal(case):
    a,b,row=case
    y,z=row[:5],row[5:]
    u,v=a//3,b//5
    blocks=defaultdict(lambda:[[[] for j in range(5)] for i in range(3)])
    for i,j,(m,c) in zip(residues(y,a),residues(z,b),terms):
        blocks[i%u,j%v][i//u][j//v].append((m[1:],c))
    equations=[]
    for table in blocks.values():
        rows=[sum(map(len,r)) for r in table]
        columns=[sum(len(r[j]) for r in table) for j in range(5)]
        def cost(pair):
            i,j=pair
            return 2*rows[i]+4*columns[j]+8*len(table[i][j])
        h,k=min(((i,j) for i in range(3) for j in range(5)),key=cost)
        for i in range(3):
            for j in range(5):
                if i!=h and j!=k:
                    f=table[i][j]+table[h][k]+[(m,-c) for m,c in table[i][k]+table[h][j]]
                    if f: equations.append(f)
    labels=list(zip((0,)+y,(0,)+z))
    distinct=[tuple(int(k==i)-int(k==j) for k in range(1,6))
              for i,j in combinations(range(6),2) if labels[i]==labels[j]]
    assert not characters.possible((7,),equations,distinct),(a,b,y,z)
    if characters.search.cache_info().currsize>2000:
        characters.search.cache_clear()
    return 1


def project(executable,poly,parents,prefix,a,b,axis,mask,workers):
    """Distribute parent rows; join children in the original parent order."""
    lines=parents.read_text().splitlines(True)
    with TemporaryDirectory(dir=prefix.parent) as tmp:
        work=Path(tmp)
        def part(i):
            source=work/str(i)
            source.write_text(''.join(lines[i*len(lines)//workers:(i+1)*len(lines)//workers]))
            output=work/('out'+str(i))
            return tuple(map(int,check_output([executable,poly,source,output,str(a),str(b),
                                                str(axis),str(mask)]).split()))
        with ThreadPoolExecutor(workers) as pool:
            counts=tuple(map(sum,zip(*pool.map(part,range(workers)))))
        for s in range(4):
            if mask>>s&1:
                with prefix.with_suffix('.'+str(s)).open('wb') as dest:
                    for i in range(workers):
                        with (work/('out'+str(i)+'.'+str(s))).open('rb') as source:
                            copyfileobj(source,dest)
    return counts


def verify(workers):
    source=Path(__file__).resolve().parent
    with TemporaryDirectory() as tmp:
        work=Path(tmp)
        lib=work/'quinary.so'
        exe=work/'project'
        check_call(['c++','-O3','-std=c++17','-shared','-fPIC',str(source/'quinary_seven.cpp'),'-o',str(lib)])
        check_call(['c++','-O3','-std=c++17',str(source/'smooth_357.cpp'),'-o',str(exe)])
        poly=work/'terms'
        poly.write_text(''.join(' '.join(map(str,(*m[1:],c)))+'\n' for m,c in terms))
        parents=work/'initial'
        pairs=[(*y[1:],*z[1:]) for y in representatives(3,moves)
               for z in representatives(5,[g for g in moves if transformed(y,g,3)==y])]
        parents.write_text(''.join(' '.join(map(str,p))+'\n' for p in pairs))
        # Each output suffix has bit 2 for a strictly higher ternary order,
        # bit 1 for a strictly higher quinary order. Mask selects admissible suffixes.
        stages=[
            ('initial','root',3,5,0,15,(2593,188,2527,2575,2400)),
            ('root.2','third',9,5,2,5,(208575,1827,0,96752,0)),
            ('third.2','fourth',27,5,2,5,(7836912,12687,0,1362,0)),
            ('fourth.2','fifth',81,5,2,5,(110322,12258,0,0,0)),
            ('root.3','both',9,5,2,10,(194400,0,75003,0,7114)),
            ('both.1','ninth',9,25,1,3,(46876875,32795,85,0,0)),
            ('ninth.1','lastfive',9,125,1,3,(53125,2125,0,0,0)),
            ('both.3','split',9,25,1,12,(4446250,0,0,630,0)),
            ('split.2','lastthree',27,25,2,5,(51030,4752,0,0,0))]
        with Pool(workers,initializer=load_library,initargs=(lib,)) as pool:
            for parent,name,a,b,axis,mask,expected in stages:
                prefix=work/name
                actual=project(exe,poly,work/parent,prefix,a,b,axis,mask,workers)
                assert actual==expected,(parent,actual,expected)
                if actual[1] and name!='root':
                    # Exact ternary order three, including root.0 and root.1,
                    # is already settled for all quinary and seven-primary orders.
                    rows=prefix.with_suffix('.0').read_text().splitlines()
                    checks=((a,b,tuple(map(int,line.split()))) for line in rows)
                    assert sum(pool.imap_unordered(terminal,checks,chunksize=6))==actual[1]
                print(parent,a,b,actual,flush=True)


if __name__=='__main__':
    parser=ArgumentParser(description=__doc__)
    parser.add_argument('-j',type=int,default=1)
    args=parser.parse_args()
    assert args.j>=1
    verify(args.j)
