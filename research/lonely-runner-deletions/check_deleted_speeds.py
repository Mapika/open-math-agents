"""Exact checks of the deleted-speed formulas, using independent global breakpoints."""
from fractions import Fraction
from itertools import combinations
from math import gcd, lcm
from random import Random


def window_value(M, removed):
    speeds = [v for v in range(1, M+1) if v not in removed]
    best = Fraction(1, M+1)
    for q in removed:
        for a in range(q):
            if gcd(a,q) != 1:
                continue
            residues = [(a*v % q, v) for v in speeds]
            i, u = min(residues)
            j, w = min((q-r, -v) for r,v in residues)
            w = -w
            x = min(Fraction(1,M+1), max(Fraction(0), Fraction(j-i,u+w)))
            best = max(best, min(i+u*x,j-w*x)/q)
    return best


def stable_value(M, removed):
    assert removed and M >= 2*max(removed)
    best = Fraction(0)
    for q in removed:
        h = 1
        while h*q in removed:
            h += 1
        C = M + (h-1)*q + 1
        while gcd(C,q) != 1:
            C += 1
        best = max(best,Fraction(h,C))
    return best


def breakpoints(M, removed):
    speeds = [v for v in range(1,M+1) if v not in removed]
    denoms = {u+v for u in speeds for v in speeds}
    best = Fraction(0)
    for d in denoms:
        for a in range(1,d//2+1):
            least = min(min((a*v)%d, (-a*v)%d) for v in speeds)
            if least*best.denominator > best.numerator*d:
                best = Fraction(least,d)
    return best


if __name__ == '__main__':
    cases = stable = 0
    def test(M, D):
        global cases, stable
        v = breakpoints(M,D)
        assert window_value(M,D)==v, (M,D,v)
        if D and M>=2*max(D):
            assert stable_value(M,D)==v, (M,D,v)
            stable += 1
        cases += 1
    for M in range(1,13):
        for bits in range((1<<M)-1):
            test(M,{i+1 for i in range(M) if bits>>i&1})
    for M in range(13,29):
        for D in combinations(range(1,M+1),2):
            test(M,set(D))
    rng=Random(83)
    for M in range(29,76):
        for k in range(1,5):
            test(M,set(rng.sample(range(1,M//2+1),k)))
    print(f'{cases} all-range comparisons with breakpoints; {stable} closed-form comparisons')
