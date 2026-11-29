"""Exact checks for the three Hermite–Padé rows and their scalar bounds."""
from fractions import Fraction as F
from functools import cache
from itertools import permutations
from math import comb, factorial


def difference(nodes, jet):
    @cache
    def rec(left, right):
        first, last = nodes[left], nodes[right]
        if first == last:
            return jet(first, right - left)
        return (rec(left + 1, right) - rec(left, right - 1)) / (last - first)
    return rec(0, len(nodes) - 1)


def det3(matrix):
    total = 0
    for perm in permutations(range(3)):
        count = sum(perm[i] > perm[j] for i in range(3) for j in range(i+1,3))
        total += (-1)**count * matrix[0][perm[0]] * matrix[1][perm[1]] * matrix[2][perm[2]]
    return total


for m in range(1, 11):
    for p, q in ((1,1), (23,10), (-12,7), (113,49)):
        x = F(p,q)
        matrix = []
        for i in range(3):
            nodes = [j for j in range(3) for _ in range(m+(i==j))]
            row = [difference(nodes, lambda j,h: (j==col)*x**h/factorial(h))
                   for col in range(3)]
            integer = sum(row[j]*10**j for j in range(3))*2**(3*m)*factorial(m)*q**m
            assert integer.denominator == 1
            matrix.append(row)
            for d in range(3*m+1):
                jet = lambda j,h: F(comb(d,h)*j**(d-h)) if h<=d else F(0)
                assert difference(nodes,jet) == (d==3*m)
        assert det3(matrix)==(-1)**m*x**(3*m)/(4**m*factorial(m)**3)
        assert any(sum(row[j]*10**j for j in range(3)) for row in matrix)
assert F(27,32)**8 < F(1,2)
for r in range(14,250):
    assert 256*(3*r+16)+1 <=2**r
print('40 exact row matrices, annihilation and normalization through degree 30, and the dyadic bounds passed.')
