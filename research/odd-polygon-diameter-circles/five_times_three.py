"""Exclude six distinct endpoints of orders 5 times powers of 3 in Shannon's problem.
Run alongside small_powers.py and support_bound.py using python-flint.
"""
from itertools import combinations, permutations, product
from small_powers import directions, dot, normalized, split, test
from support_bound import residual


def first_digits(support):
    actions = [tuple(2*i+(j^w) for i,w in zip(pi,swaps) for j in range(2))
               for pi in permutations(range(3)) for swaps in product(range(2),repeat=3)]
    assert all({tuple(v[i] for i in a):c for v,c in support.items()}==support for a in actions)
    def orbits(p, group):
        return {min(normalized(tuple(x[i] for i in a),p) for a in group)
                for d in directions(5,p) for x in [(0,)+d]}
    pairs=[]
    for y in sorted(orbits(5,actions)):
        stabilizer=[a for a in actions if normalized(tuple(y[i] for i in a),5)==y]
        pairs.extend((y,z) for z in sorted(orbits(3,stabilizer)))
    assert len(pairs)==2593
    return pairs


def digits(z,q):
    if q==1:
        yield z
        return
    anchor=next(i for i,x in enumerate(z) if x%3)
    assert z[0]==0 and z[anchor]==1
    free=[i for i in range(1,6) if i!=anchor]
    for step in product(range(3),repeat=len(free)):
        x=list(z)
        for i,d in zip(free,step):
            x[i]+=q*d
        yield tuple(x)


def screen(F,parents,q):
    """Test exact order 3q and the separate necessary condition at larger orders."""
    order=3*q
    candidates=[]
    zeros=0
    tested=0
    weights={}
    for y,z in parents:
        if y not in weights:
            weights[y]=[(m,dot(m,y)%5,c) for m,c in F.items()]
        for x in digits(z,q):
            tested+=1
            bins=[[0]*5 for _ in range(order)]
            for m,k,c in weights[y]:
                bins[dot(m,x)%order][k]+=c
            reduced=[tuple(row[k]-row[0] for k in range(1,5)) for row in bins]
            if all(row==reduced[i%q] for i,row in enumerate(reduced)):
                zeros+=1
                assert len(set(zip(y,x)))<6
            if all(all(c%3==0 for c in row) for row in reduced):
                candidates.append((y,x))
    print('3-primary order',order,'tested',tested,'exact zeros',zeros,
          'higher-order candidates',len(candidates),flush=True)
    return candidates


def unresolved(F,parents,order):
    comparisons=[(a,b,tuple(int(i==a)-int(i==b) for i in range(1,6)))
                 for a,b in combinations(range(6),2)]
    result=[]
    for y,z in parents:
        sums=[]
        for g in split(F.items(),z,order).values():
            bins=split(g,y,5)
            ref=min(range(5),key=lambda j:len(bins[j]))
            for j in range(5):
                if j!=ref and (bins[j] or bins[ref]):
                    sums.append([(v[1:],c) for v,c in bins[j]]+
                                [(v[1:],-c) for v,c in bins[ref]])
        live=[e for a,b,e in comparisons if y[a]==y[b] and z[a]==z[b]]
        if test(3,sums,live):
            result.append((y,z))
    print('unresolved projections at',order,len(result),flush=True)
    return result


def patterns(rows,q):
    h=q//3
    return {(y,tuple(x%h for x in z),tuple(x//h for x in z)) for y,z in rows}


def main():
    F=residual()
    assert len(F)==657 and all(sum(v)==0 for v in F)
    base=first_digits(F)
    three=screen(F,base,1)
    nine=unresolved(F,screen(F,three,3),9)
    twenty_seven=unresolved(F,screen(F,nine,9),27)
    eighty_one=unresolved(F,screen(F,twenty_seven,27),81)
    models=patterns(twenty_seven,27)
    assert len(models)==8 and models==patterns(eighty_one,81)
    for y,b,t in models:
        assert y==b and set(b)=={0,1}
        low=[dot(v,b) for v in F]
        assert max(low)-min(low)<9
    print('Eight scale-independent templates certify every exponent.')


if __name__=='__main__':
    main()
