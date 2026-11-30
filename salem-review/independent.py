"""Independent audit of the backwards obstructions; use Python, SymPy and its Python ground types."""

from fractions import Fraction
from math import ceil, floor

from sympy import ZZ
from sympy.polys.fields import field


def enclosures(values, j, b, nonnegative):
    # For every m >= n use r_m >= r_n to bound the increment and the residual e_n.
    n = len(values) - 2
    u, w = values[-2:]
    l = w / u
    t = l + 1 / (u * (l - 1))
    H = 1 / (l - 1)**2

    # Eliminate lambda by substituting (u_n - e_n)/q^n.
    # (q^2-1)/q^N is decreasing for N>=3 and q>=8/3.
    N = n + j + 1
    assert N >= 3
    cmin = (u - H) * (t**2 - 1) / t**N
    cmax = u * (l**2 - 1) / l**N
    blo, bhi = (b*l, b*t) if nonnegative else (b*t, b*l)
    A = 1 / l**2
    return blo - cmax - (1/(l-1) + A), bhi - cmin + A


def rational_sign(z, weak=False):
    for p, allow_zero in [(z.denom, False), (z.numer, weak)]:
        assert all(c >= 0 for c in p.values()), p
        assert p.get((0,), 0) >= int(not allow_zero), p


def uniform():
    K, x = field("x", ZZ)
    a = 4+x
    p = a.numer
    vals = [p, p*p-1]
    # Direct division of the squared current polynomial by the preceding one.
    for i in range(7):
        quotient, remainder = (vals[-1]**2).div(vals[-2])
        candidate = quotient + int(remainder.LC >= 0)
        det = candidate*vals[-2] - vals[-1]**2
        rational_sign(K(det))
        rational_sign(K(vals[-2]-det), weak=True)
        rational_sign(K(candidate))
        vals.append(candidate)
    vals = [K(v) for v in vals]
    rational_sign(vals[-2] - 1 / (vals[-1]/vals[-2] - 1)**2)
    chain = [a, K.one, K.zero, -K.one, -a]
    for j,b in enumerate(chain):
        low, high = enclosures(vals,j,b,j <= 2)
        left = chain[j+1]-1 if j<4 else -a*a
        right = chain[j+1]+1 if j<4 else 1-a*a
        rational_sign(low-left)
        rational_sign(right-high)
        print(f'uniform step {j+1}: polynomial signs passed, numerator degrees',
              (low-left).numer.degree(), (right-high).numer.degree())


def literal(a,n):
    u = [a,a*a-1]
    for _ in range(n):
        u.append(1+u[-1]**2//u[-2])
    return list(map(Fraction,u))


def test(a,n,verbose=False):
    u = literal(a,n)
    b = a
    expect = [1,0,-1,-a,-9] if a == 3 else [1,0,-1,-a]
    for j in range(len(expect)+1):
        low, high = enclosures(u,j,b,b>=0)
        if verbose:
            scale = 10**9
            print(f'a={a} step {j+1}, enclosure in units of 1e-9:',
                  floor(scale*low),ceil(scale*high))
        m, M = ceil(low), floor(high)
        if j==len(expect):
            assert m>M
        else:
            assert m==M==expect[j]
            b=m


if __name__ == '__main__':
    uniform()
    test(3,25,True)
    test(4,7,True)
    for a in list(range(5,501)) + [1009,10007,10**20+37]:
        test(a,7)
    print('Independent literal checks passed through 500 and at three larger seeds.')
    values = literal(3,6000)
    u,w = values[-2:]
    l = w/u
    t = l + 1 / (u*(l-1))
    assert Fraction(27899,10000) < l
    assert l<t<(w+1)/u
    print('The Salem argument uses the limiting ratio inside the closed interval of the separate Pisot certificate.')
