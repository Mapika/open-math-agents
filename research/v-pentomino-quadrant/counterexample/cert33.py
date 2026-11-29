"""Encode the seven exhaustive cases for a 215-tile packing of the 33-square."""
from itertools import combinations,product
from pathlib import Path
import sys
from pysat.card import CardEnc, EncType, ITotalizer

PROFILES = ((3,3,3,3,2),(3,3,3,4,1),(3,3,3,5,0),(3,3,4,4,0),(3,4,4,3,0))
PAIRS = (((0,0),(2,0)),((0,3),(3,2)))
def generate(case,path):
    if not 0<=case<7:raise ValueError(case)
    n=33
    cells={xy:[] for xy in product(range(n),repeat=2)}
    var=0
    for x,y,a,b in product(range(n-2),range(n-2),range(2),range(2)):
        var+=1
        for xy in ({(x+2*a,y+j) for j in range(3)}|{(x+j,y+2*b) for j in range(3)}):
            cells[xy].append(var)
    cl=[];groups=[[] for _ in range(5)]
    for (x,y),v in cells.items():
        if case<2 and max(x,y)<16:
            if (x,y) in PAIRS[case]:
                cl.extend([[-k] for k in v]);continue
        else:
            var+=1;v.append(var)
            g=2*(x>=n-16)+(y>=n-16) if max(min(x,n-1-x),min(y,n-1-y))<16 else 4
            groups[g].append(var)
        cl.append(v);cl.extend([-i,-j] for i,j in combinations(v,2))
    if case<2:
        extra=groups[4][:]
        for corner in groups[1:4]:
            with ITotalizer(lits=corner,ubound=8,top_id=var) as t:
                var=t.top_id;cl+=t.cnf.clauses;extra.extend(t.rhs[2:])
        c=CardEnc.atmost(extra,bound=6,top_id=var);var=max(var,c.nv);cl+=c.clauses
    else:
        for g,c in zip(groups,PROFILES[case-2]):
            card=CardEnc.atmost(g,bound=c,top_id=var,encoding=EncType.seqcounter)
            var=max(var,card.nv);cl+=card.clauses
    with Path(path).open('w') as fp:
        print('p cnf',var,len(cl),file=fp)
        for c in cl:print(*c,0,file=fp)
if __name__=='__main__':generate(int(sys.argv[1]),sys.argv[2])
