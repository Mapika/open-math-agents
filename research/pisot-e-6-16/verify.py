"""Exact certificate of the two exclusions for the nearest-integer sequence E(6,16)."""
from collections import Counter
from fractions import Fraction
from math import ceil, floor

BITS = 224
UNIT = 1 << BITS

def add(x, y):
    return x[0] + y[0], x[1] + y[1]

def sub(x, y):
    return x[0] - y[1], x[1] - y[0]

def scale(v, x):
    return min(v*x[0], v*x[1]), max(v*x[0], v*x[1])

def mul(x, y):
    values = [a*b for a in x for b in y]
    return min(values)//UNIT, -((-max(values))//UNIT)

def inv(x):
    assert x[0] > 0
    return UNIT**2//x[1], -((-UNIT**2)//x[0])

def pt(integer):
    return UNIT*integer, UNIT*integer

def ratio_interval():
    u, v = 6, 16
    while u.bit_length() < BITS + 32:
        u, v = v, (2*v*v+u)//(2*u)
    ratio, error = Fraction(v,u), Fraction(5,6*u)
    return floor(UNIT*(ratio-error)), ceil(UNIT*(ratio+error))

def verify():
    L = ratio_interval()
    assert Fraction(2699,1000)*UNIT < L[0] <= L[1] < Fraction(27,10)*UNIT
    inverse = inv(L)
    levels = Counter()
    one = pt(1)
    def node(previous, c, p, q, radius):
        n = len(c)
        levels[n] += 1
        assert n < 51 and radius[0] > 0
        last = c[-1] if c else pt(0)
        middle = pt(0)
        for j in range(1,n):
            middle = sub(middle,mul(q[j],c[n-j]))
        center = sub(mul(L,add(pt(previous),middle)),last)
        width = mul(L,radius)
        lo = -((width[1]-center[0])//UNIT)
        hi = (center[1]+width[1])//UNIT
        for u in range(lo,hi+1):
            if (n==0 and u<=0) or (n==1 and previous==1 and u==0):
                continue
            nxt = mul(add(sub(pt(u),scale(previous,L)),last),inverse)
            g = mul(sub(nxt,middle),inv(radius))
            if g[1] < -UNIT or UNIT < g[0]:
                continue
            assert -UNIT < g[0] <= g[1] < UNIT
            if n:
                pp = [p[0]]+[add((p+[pt(0)])[j],mul(g,q[n-j])) for j in range(1,n+1)]
                qq = [q[0]]+[add((q+[pt(0)])[j],mul(g,p[n-j])) for j in range(1,n+1)]
            else:
                pp, qq = [g], [one]
            node(u,c+[nxt],pp,qq,mul(radius,sub(one,mul(g,g))))
    node(0,[],[],[],one)
    assert sum(levels.values()) == 34820 and max(levels)==50
    # A Salem recurrence requires |stencil(z,6,16,43)| <= (1+L)/2.
    L2=mul(L,L)
    d0=add(sub(pt(43),scale(32,L)),scale(6,L2))
    offset=sub(sub(pt(16),scale(12,L)),mul(L,d0))
    assert 2*add(offset,scale(2,L2))[1] < -UNIT-L[1]
    assert 2*add(offset,scale(3,L2))[0] > UNIT+L[1]
    print('224-bit ratio enclosure:', L)
    print('Schur levels:',[levels[i] for i in range(52)])
    print('No integral predecessor passes the Salem stencil.')
if __name__=='__main__':
    verify()
