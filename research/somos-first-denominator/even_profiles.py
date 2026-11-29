"""Exact reversed first-block arithmetic modulo 16, for even Somos orders."""
from math import gcd

weights = (1, 1, 2, 4, 8)
B = (15,14,11,6,10,4,4,8,8)
def at(v, i): return v[i] if 0 <= i < len(v) else 0

def transfer(v, bit):
    out = [sum(c * at(v, 2*j+bit-i) for i,c in enumerate(B)) % 16
           for j in range((len(v) + len(B))//2 + 1)]
    while out and not out[-1]:
        out.pop()
    return tuple(out)

def first_residue(d,v):
    centers = []
    while d:
        centers.append((d,v))
        v = transfer(v, d % 2)
        d //= 2
    total = sum(sum(v[:d]) for d,v in centers)
    weighted = sum(2**j * sum(at(v,d-j) for d,v in centers) for j in (1,2,3))
    return (total-14-weighted) % 16

h = [((s+1)*4**s - 2**s)%16 for s in range(9)]
V = tuple(sum(w*at(h,s-i) for i,w in enumerate(weights)) % 16 for s in range(9))
assert V == (0,6,2,0,8,0,0,0,0)
V = V[:5]
A = transfer(V,0)
C = transfer(A,0)
F = transfer(C,1)
assert (A,C,F) == ((0,2,2,4,8),(0,10,2,12,8),(6,14,4,8))
assert transfer(C,0) == C
four = [(2,2,4,8),(14,14,12,8),(10,2,12,8),F]
assert [[four.index(transfer(v,e)) for e in (0,1)] for v in four] == [[1,2],[0,3],[3,2],[2,3]]
assert all(sum(v)%16==0 for v in [V,A,C]+four)
assert [first_residue(d,C) for d in range(4,8)] == [0,8,12,4]
assert [[first_residue(d,v) for v in four] for d in range(4,8)] == [[8,12,8,12],[12,8,12,8],[4,0,4,0],[0,4,0,4]]

def predicted(m):
    d = m
    v = V
    while d >= 8:
        v = transfer(v, d % 2)
        d //= 2
    return first_residue(d, v) % gcd(m,16)

if __name__ == '__main__':
    for m in [16,24,32,40,48,56,64,128,256]:
        print(m,predicted(m))
