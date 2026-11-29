"""Exact integer interval check for the inverse partition approximation."""
from math import isqrt

S = 10**24

def ceildiv(a,b):
    return -(-a//b)

def sqrt_bounds(a,b):
    v = isqrt(a*S*S//b)
    return v,v+1

def exp_bounds(l,h):
    # Scale to [0,1] for Taylor, then square seven times.
    l,h = l//128,ceildiv(h,128)
    assert 0 <= l <= h <= S
    lo = hi = termlo = termhi = S
    for i in range(1,33):
        termlo = termlo*l//(S*i)
        termhi = ceildiv(termhi*h,S*i)
        lo += termlo
        hi += termhi
    hi += 2*ceildiv(termhi*h,33*S)
    for _ in range(7):
        lo,hi = lo*lo//S,ceildiv(hi*hi,S)
    return lo,hi

def bounds(m):
    # The argument of f is m/2. All intervals have scale S.
    a,b = sqrt_bounds(m,3)
    pil,pih = 31415926535*S//10**10,31415926536*S//10**10
    l,h = exp_bounds(a*pil//S,ceildiv(b*pih,S))
    sl,sh = sqrt_bounds(3,1)
    return l*S//(2*m*sh),ceildiv(h*S,2*m*sl)

p=[1]+[0]*120
for part in range(1,121):
    for n in range(part,121):
        p[n] += p[n-part]
assert p[9]*S < bounds(17)[0]
for n in range(10,121):
    assert bounds(2*n-1)[1] < p[n]*S < bounds(2*n+1)[0]
print('Strict half-integer brackets verified for 10..120; n=9 fails.')
