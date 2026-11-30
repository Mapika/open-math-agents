"""Exact two- and three-dimensional central support test for prime powers.

Run beside support_bound.py using Python 3.8+ and the standard library.
Tuples of six integers represent Laurent exponents of total weight zero.
"""
from collections import defaultdict
from itertools import combinations, permutations, product
from functools import reduce
from math import gcd

from support_bound import residual


def primitive(entries):
    size = reduce(gcd, entries, 0)
    if not size:
        return ()
    if next(value for value in entries if value) < 0:
        size = -size
    return tuple(value // size for value in entries)


def dot(a, b):
    return sum(x*y for x, y in zip(a, b))


def det3(a, b, c, i, j, k):
    return (a[i]*(b[j]*c[k]-b[k]*c[j])
            - a[j]*(b[i]*c[k]-b[k]*c[i])
            + a[k]*(b[i]*c[j]-b[j]*c[i]))


pairs = list(combinations(range(5), 2))
triples = list(combinations(range(5), 3))


def plane(a, b):
    return primitive(tuple(a[i]*b[j]-a[j]*b[i] for i, j in pairs))


def space(a, b, c):
    return primitive(tuple(det3(a, b, c, i, j, k) for i, j, k in triples))


def gram2(a, b):
    return dot(a, a)*dot(b, b)-dot(a, b)**2


def gram3(a, b, c):
    length = (dot(a, a), dot(b, b), dot(c, c))
    ab, ac, bc = dot(a, b), dot(a, c), dot(b, c)
    return (length[0]*length[1]*length[2] + 2*ab*ac*bc
            -length[0]*bc**2-length[1]*ac**2-length[2]*ab**2)


def possible(weights, prime):
    # weights excludes the constant coefficient -48.
    total = sum(weights) - 48
    if total % prime:
        return False
    target = total // prime
    if target == 0:
        return True
    count = len(weights) + 1
    positives = sum(value > 0 for value in weights)
    if (positives if target > 0 else count - positives) < prime:
        return False
    # Each of the other p-1 buckets needs at least one term.
    free = count - prime
    candidates = sorted(weights)
    lower = -48 + sum(min(value, 0) for value in candidates[:free])
    upper = -48 + sum(max(value, 0) for value in reversed(candidates[-free:])) if free else -48
    return lower <= target <= upper


def verify():
    f = residual()
    assert len(f) == 657 and f[(0,)*6] == -48
    assert all(sum(v) == 0 and dot(v, v) <= 10 for v in f)
    assert max(dot(tuple(x-y for x,y in zip(a,b)),tuple(x-y for x,y in zip(a,b)))
               for a,b in combinations(f,2)) == 40
    rays = defaultdict(list)
    for vector in f:
        if any(vector):
            rays[primitive(vector)].append(vector)
    directions = sorted(rays)
    # For a fixed direction, the shortest actual support point minimizes its
    # contribution to the volume of a basis containing that direction.
    shortest = {key: min(rays[key], key=lambda v: dot(v,v)) for key in directions}
    assert max(len(rays[key])+1 for key in directions) <= 5
    assert max(sum(max(0,f[v]) for v in rays[key]) for key in directions) <= 20
    planes = defaultdict(set)
    for a,b in combinations(directions,2):
        planes[plane(a,b)].update((a,b))
    assert len(planes) == 31724
    counts = [0, 0]
    for keys in planes.values():
        weights = [f[v] for key in keys for v in rays[key]]
        # At larger primes the plane contains fewer than p monomials.
        assert len(weights)+1 <= 19
        if sum(weights) == 48 or any(possible(weights,p) for p in (17,19)):
            counts[0] += 1
            basis = [shortest[key] for key in keys]
            assert min(gram2(a,b) for a,b in combinations(basis,2)) <= 4
    print("planes",len(planes),"admissible",counts[0],flush=True)
    actions = [tuple(2*i+(v^bit) for i,bit in zip(order,flips) for v in (0,1))
               for order in permutations(range(3)) for flips in product(range(2), repeat=3)]
    for perm in actions:
        assert all(f[tuple(v[j] for j in perm)] == weight for v,weight in f.items())
    anchors = [v for v in directions if v==min(primitive(tuple(v[j] for j in perm)) for perm in actions)]
    visited = 0
    for anchor in anchors:
        subspaces = defaultdict(set)
        for b,c in combinations(directions,2):
            key = space(anchor,b,c)
            if key:
                subspaces[key].update((anchor,b,c))
        for keys in subspaces.values():
            visited += 1
            weights = [f[v] for key in keys for v in rays[key]]
            if not any(possible(weights,p) for p in (17,19)):
                continue
            counts[1] += 1
            basis = [shortest[key] for key in keys]
            assert any(0 < gram3(a,b,c) <= 36 for a,b,c in combinations(basis,3))
    print("three-spaces counted over representative anchor rays",visited,"admissible",counts[1])


if __name__ == "__main__":
    verify()
