"""Exact closed-disk tests on all generalized-snake words through length nine."""
from functools import cache, reduce
from itertools import product
from math import comb, gcd


def multiply(a, b):
    result = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            result[i+j] += x*y
    return result


@cache
def numerator(word):
    n = len(word) + 1
    last = word[-1:] or 'L'
    prefix = word.rstrip(last)
    if not prefix:
        return [comb(n+1,i)*comb(n+1,i+1)//(n+1) for i in range(n+1)]
    run = len(word)-len(prefix)
    short = numerator(prefix[:-1])
    a = multiply(short, numerator(last*run))
    b = multiply(numerator(prefix), numerator(last*(run-1)))
    c = multiply(multiply(short, [1, 1]), numerator(last*(run-1)))
    return [x+y-z for x,y,z in zip(a,b,c,strict=True)]


def residual(word):
    n = len(word)+1
    row = [0]*(n+1)
    for i, weight in enumerate(numerator(word)):
        poly = [1]
        for indices in (range(1-i, 1), range(n+3, 2*n+3-i)):
            for j in indices:
                poly = multiply(poly,[n+1,2*j-n-3])
        row = [a+weight*b for a,b in zip(row,poly,strict=True)]
    return row


def escapes(row):
    while len(row)>1:
        lead, last = row[0], row[-1]
        if abs(lead)<abs(last):
            return True
        if abs(lead)==abs(last):
            raise ArithmeticError('boundary case unresolved')
        row = [lead*a-last*b for a,b in zip(row,reversed(row))][:-1]
        content = reduce(gcd,row)
        row = [x//content for x in row]
    return False


if __name__=='__main__':
    for size in range(10):
        words = [''.join(w) for w in product('LR',repeat=size)]
        outside = [w for w in words if escapes(residual(w))]
        expected = ['LRLRLRLRL', 'RLRLRLRLR'] if size == 9 else []
        assert outside == expected
        print(f'Length {size}: {len(outside)} of {len(words)} words escape.')
