"""Verify the two finite seed cycles and all reverse-branch identities in a finite sample."""
from math import isqrt

def root(n):
    return isqrt(n - 1) + 1 if n else 0

def step(n):
    q = root(n)
    return q*(q*q - n)

def iterate(n, k):
    for _ in range(k):
        n = step(n)
    return n

def period(n):
    v, k = step(n), 1
    while v != n:
        assert v > 0
        v, k = step(v), k + 1
    return k

def T(z):
    return z*z + z + 2

def U(z):
    assert z % 5 == 3
    return 25*z*z - (z+2)//5

def decode(y):
    q = root(y)
    if q*q-y == q-2:
        return 'T',q-1
    assert q % 5 == 0 and (q//5+2)//5 == q*q-y
    return 'U',q//5

assert iterate(2222,2) == 2079 and period(2079) == 38
assert iterate(2223,3) == 5832 and period(5832) == 6
for z in range(5,100001):
    y = T(z)
    assert (iterate(y,2), iterate(y+1,3)) == (z,z+1)
    assert decode(y) == ('T',z)
    if z%5 == 3:
        y = U(z)
        assert (iterate(y,2),iterate(y+1,3)) == (z+1,z)
        assert decode(y) == ('U',z)
z0 = T(2222)
front = [(z0,0)]
all_nodes = {z0}
for _ in range(3):
    up = []
    for z,flip in front:
        a = T(T(T(z)))
        b = U(z)
        steps = 0
        while b%5 != 3:
            steps += 1
            b = T(b)
        assert steps <= 3 and a%5 == 3
        for child,order in ((a,flip), (b,1-flip)):
            assert child not in all_nodes
            all_nodes.add(child)
            up.append((child,order))
    front = up
assert len(all_nodes) == 15 and sum(f for _,f in front) == 4
print('Both seed cycles, sampled branch identities and the first three binary levels verified.')
