"""Check the two small-dimensional central-fiber bounds in mixed-orders.md.

Run with standard Python 3 beside support_bound.py from the cited prime-power
release. All determinants, normalized Plucker coordinates and masses are integer.
"""
from collections import defaultdict, Counter
from itertools import combinations, permutations, product
from math import gcd
from functools import reduce
from support_bound import residual, variable, plus, times

def primitive(v):
    common = reduce(gcd, v, 0)
    if not common:
        return ()
    sign = 1 if next(x for x in v if x) > 0 else -1
    return tuple(sign*(x//common) for x in v)

def dot(a, b):
    return sum(x*y for x,y in zip(a,b))

def det3(a,b,c,i,j,k):
    return (a[i]*(b[j]*c[k]-b[k]*c[j])
            - a[j]*(b[i]*c[k]-b[k]*c[i]) + a[k]*(b[i]*c[j]-b[j]*c[i]))

pairs = list(combinations(range(5), 2))
triples = list(combinations(range(5), 3))

def plane(a,b):
    return primitive(tuple(a[i]*b[j]-a[j]*b[i] for i,j in pairs))

def three(a,b,c):
    return primitive(tuple(det3(a,b,c,i,j,k) for i,j,k in triples))

def gram2(a,b):
    return dot(a,a)*dot(b,b) - dot(a,b)**2

def gram3(a,b,c):
    x,y,z = dot(a,a),dot(b,b),dot(c,c)
    f,g,h = dot(a,b),dot(b,c),dot(c,a)
    return x*y*z - x*g*g - y*h*h - z*f*f + 2*f*g*h

def residual5():
    a,b,c,e,f = [variable(i,1) for i in range(5)]
    A,B,C,E,F = [variable(i,-1) for i in range(5)]
    u = plus(plus(plus(a,b),c),times(times(b,c),A),-1)
    v = plus(plus(plus(A,B),C),times(times(B,C),a),-1)
    return plus(plus(plus(times(u,v),times(plus(E,F),u),-1),times(plus(e,f),v),-1),
                plus(times(e,F),times(f,E)),2)

def basic(poly, size, radius, diameter, constant):
    assert len(poly) == size and sum(poly.values()) == 0
    assert all(sum(v) == 0 for v in poly) and poly[(0,)*6] == constant
    assert max(dot(v,v) for v in poly) == radius
    assert max(sum((x-y)**2 for x,y in zip(v,w)) for v,w in combinations(poly,2)) == diameter
    for c in poly.values():
        a = abs(c)
        for p in (2,3,5):
            while a%p == 0:
                a //= p
        assert a == 1

def verify():
    basic(residual5(), 23, 6, 24, 4)
    f = residual()
    basic(f, 657, 10, 40, -48)
    rays = defaultdict(list)
    for v in f:
        if any(v):
            rays[primitive(v)].append(v)
    lines = list(rays)
    short = {a:min(rays[a],key=lambda v:dot(v,v)) for a in lines}
    weight = {a:sum(max(12*f[v],-f[v]) for v in rays[a]) for a in lines}
    assert max(weight.values()) < 12*48
    planes = defaultdict(set)
    for a,b in combinations(lines,2):
        planes[plane(a,b)].update((a,b))
    num2 = 0
    for inside in planes.values():
        if sum(weight[a] for a in inside) >= 12*48:
            num2 += 1
            assert any(0 < gram2(short[a],short[b]) <= 4 for a,b in combinations(inside,2))
    assert len(planes) == 31724 and num2 == 26
    actions = [tuple(2*i+(j^bit) for i,bit in zip(order,flips) for j in (0,1))
               for order in permutations(range(3)) for flips in product((0,1),repeat=3)]
    for perm in actions:
        assert all(f[tuple(v[i] for i in perm)] == c for v,c in f.items())
    anchors = [v for v in lines if v == min(primitive(tuple(v[i] for i in perm)) for perm in actions)]
    num3 = seen = 0
    for anchor in anchors:
        spaces = defaultdict(set)
        for a,b in combinations(lines,2):
            key = three(anchor,a,b)
            if key:
                spaces[key].update((anchor,a,b))
        for inside in spaces.values():
            seen += 1
            if sum(weight[a] for a in inside) < 12*48:
                continue
            num3 += 1
            assert any(0 < gram3(short[a],short[b],short[c]) <= 60
                       for a,b,c in combinations(inside,3))
    print('central planes',num2,'of',len(planes))
    print('central three-spaces, counted over symmetry representatives',num3,'of',seen)
    print('all central row and coefficient bounds checked')
if __name__ == '__main__':
    verify()
