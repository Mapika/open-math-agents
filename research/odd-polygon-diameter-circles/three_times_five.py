"""Exclude triple circle incidences at every order 3*5^a.
Run alongside small_powers.py, support_bound.py and five_support.py.
"""
from itertools import combinations, permutations, product
from five_support import support
from small_powers import directions, normalized, possible, split, test
from support_bound import residual


def actions(n):
    if n==5:
        return [(0,*a,*b) for a in permutations((1,2)) for b in permutations((3,4))]
    return [tuple(2*i+(j^w) for i,w in zip(pi,nu) for j in range(2))
            for pi in permutations(range(3)) for nu in product(range(2),repeat=3)]


def representatives(n, moves):
    values=set()
    for d in directions(n-1,3):
        x=(0,)+d
        values.add(min(normalized(tuple(x[i] for i in m),3) for m in moves))
    return sorted(values)


def excluded(F, y):
    bins=split(F.items(),y,3)
    anchor=min(range(3),key=lambda j:len(bins[j]))
    sums=[]
    for j in range(3):
        if j!=anchor and (bins[j] or bins[anchor]):
            sums.append([(v[1:],c) for v,c in bins[j]]+[(v[1:],-c) for v,c in bins[anchor]])
    comparisons=[tuple(int(i==a)-int(i==b) for i in range(1,len(y)))
                 for a,b in combinations(range(len(y)),2) if y[a]==y[b]]
    return not test(5,sums,comparisons)


def main():
    for n,F,expected in [(5,support(),19),(6,residual(),13)]:
        moves=actions(n)
        assert all({tuple(v[i] for i in m):c for v,c in F.items()}==F for m in moves)
        choices=representatives(n,moves)
        assert len(choices)==expected
        for i,y in enumerate(choices,1):
            assert excluded(F,y), ('unresolved',y)
            print(n,i,'of',expected,'excluded',y,flush=True)
            possible.cache_clear()
if __name__=='__main__':
    main()
