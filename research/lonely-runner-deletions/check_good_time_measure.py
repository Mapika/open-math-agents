"""Compare the exact tail with the union of all bad-time intervals."""
from fractions import Fraction as Q
from math import gcd


def exact(M, holes, z):
    total = Q()
    for q in holes:
        h = 1
        while h*q in holes:
            h += 1
        for w in range(M-q+1,M+1):
            if gcd(q,w)==1:
                gain = 1-z*(q+Q(w,h))
                total += 2*max(0,gain)/Q(q*w)
    return total


def direct(M, holes, z):
    if z >= Q(1,2):
        return Q()
    intervals = sorted((max(0,(k-z)/v),min(1,(k+z)/v))
                       for v in range(1,M+1) if v not in holes
                       for k in range(v+1))
    end = length = Q()
    for a,b in intervals:
        if a > end:
            length += a-end
        end = max(end,b)
    return length+1-end


if __name__ == '__main__':
    checks = 0
    for M in range(2,17):
        for bits in range(1,1<<(M//2)):
            D = {i+1 for i in range(M//2) if bits>>i&1}
            for z in {Q(1,M+1),Q(1,M),Q(3,2*M),Q(2,M),Q(1,3)}:
                assert direct(M,D,z)==exact(M,D,z),(M,D,z)
                checks += 1
    print(f'{checks} exact measures agree with direct interval unions')
