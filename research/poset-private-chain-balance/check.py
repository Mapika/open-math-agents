"""Exact two-chain checks with every admissible pair of endpoint barriers."""
from fractions import Fraction
from math import comb

def check(length, others, first, last):
    # x_1 must precede outside rank first (if first<=others), and
    # outside rank last must precede x_length (if last>0).
    def ok(i, j):
        return (i > 0 or j < first) and (i < length or j >= last)
    forward = [[0]*(others+1) for _ in range(length+1)]
    reverse = [[0]*(others+1) for _ in range(length+1)]
    for i in range(length+1):
        for j in range(others+1):
            if ok(i,j):
                forward[i][j] = (i == j == 0) + (forward[i-1][j] if i else 0) + (forward[i][j-1] if j else 0)
    for i in range(length,-1,-1):
        for j in range(others,-1,-1):
            if ok(i,j):
                reverse[i][j] = ((i,j)==(length,others)) + (reverse[i+1][j] if i<length else 0) + (reverse[i][j+1] if j<others else 0)
    total = forward[-1][-1]
    event = Fraction(total,comb(length+others,others))
    assert event >= Fraction(length*(length-1),(length+others)*(length+others-1))
    def peak(k):
        if others == 1:return 1
        t=Fraction(k,others-1)
        return others*comb(others-1,k)*t**k*(1-t)**(others-1-k)
    k=min(range(others),key=peak)
    atoms = [Fraction(forward[i][k]*reverse[i][k+1],total) for i in range(length+1)]
    assert sum(atoms)==1
    assert max(atoms) <= Fraction(peak(k),length+1)/event

if __name__=='__main__':
    cases=0
    for length in (2,3,9,24,96):
        for others in range(1,13):
            for first in range(1,others+2):
                for last in range(others+1):
                    check(length,others,first,last)
                    cases+=1
    print(cases, "endpoint-barrier tests passed")
