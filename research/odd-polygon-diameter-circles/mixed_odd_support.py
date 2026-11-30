"""Finite checks for the 347 theorem. Run beside mixed_support.py and support_bound.py."""
from collections import Counter, defaultdict
from itertools import combinations, permutations, product
from mixed_support import residual, residual5, primitive, dot, plane, three, gram2, gram3

def has_odd_prime_divisor(n):
    n = abs(n)
    assert n
    while n%2 == 0:
        n //= 2
    return n != 1

def verify():
    f = residual()
    for polynomial in (residual5(), f):
        counts = Counter(polynomial.values())
        assert all(multiplicity <= 24 for c,multiplicity in counts.items()
                   if has_odd_prime_divisor(c))
    rays = defaultdict(list)
    for v in f:
        if any(v):
            rays[primitive(v)].append(v)
    weight = {a:sum(max(2*f[v],-f[v]) for v in points) for a,points in rays.items()}
    short = {a:min(points,key=lambda v:dot(v,v)) for a,points in rays.items()}
    assert max(weight.values()) < 96
    planes = defaultdict(set)
    for a,b in combinations(rays,2):
        planes[plane(a,b)].update((a,b))
    plane_count = 0
    for group in planes.values():
        if sum(weight[a] for a in group) >= 96:
            plane_count += 1
            assert any(0 < gram2(short[a],short[b]) <= 11 for a,b in combinations(group,2))
    actions = [tuple(2*i+(j^s) for i,s in zip(o,bits) for j in (0,1))
               for o in permutations(range(3)) for bits in product((0,1),repeat=3)]
    assert all(f[tuple(v[i] for i in perm)] == c for perm in actions for v,c in f.items())
    anchors = [v for v in rays if min(primitive(tuple(v[i] for i in perm)) for perm in actions) == v]
    seen = space_count = 0
    for anchor in anchors:
        spaces = defaultdict(set)
        for a,b in combinations(rays,2):
            key = three(anchor,a,b)
            if key:
                spaces[key].update((anchor,a,b))
        for group in spaces.values():
            seen += 1
            if sum(weight[a] for a in group) >= 96:
                space_count += 1
                assert any(0 < gram3(short[a],short[b],short[c]) <= 114
                           for a,b,c in combinations(group,3))
    assert (len(planes),plane_count,seen,space_count) == (31724,83,172852,5024)
    print('eligible planes',plane_count,'of',len(planes))
    print('eligible three-spaces, counted over representative anchors',space_count,'of',seen)
    print('signed coefficient multiplicities and central Gram bounds verified')
if __name__ == '__main__':
    verify()
