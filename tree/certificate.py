"""Exclude a Pisot number in the S(3,8) ratio interval. Requires python-flint."""
from collections import Counter
from flint import arb as Ball, ctx, fmpz


def reciprocal_interval():
    a, b = fmpz(3), fmpz(8)
    for _ in range(6000):
        a, b = b, b*b//a + 1
    return (Ball(a)/(b+1)).union(Ball(a)/b)


def combine(x, y, multiplier):
    return [xi + multiplier*yi for xi, yi in zip(x, y)]


def enumerate_prefixes(p):
    zero, one = Ball(0), Ball(1)
    counts = Counter()

    def visit(a, b, c, d, prefix, radius):
        n = len(prefix)
        assert n < 100 and radius > 0
        counts[n] += 1
        central = a[n] - sum(c[i]*prefix[n-i] for i in range(1,n+1))
        central /= p
        lo = int((central-radius).lower().ceil().unique_fmpz())
        hi = int((central+radius).upper().floor().unique_fmpz())
        if n == 0:
            lo = max(lo, 1)
        for coeff in range(lo, hi+1):
            # For a noncancelled pole, Schwarz's lemma excludes f=1+0*z+...
            if prefix == [1] and coeff == 0:
                continue
            alpha = (coeff-central)/radius
            if abs(alpha) > 1:
                continue
            assert abs(alpha) < 1
            aa = combine(a,b,alpha) + [zero]
            bb = [zero] + combine(b,a,alpha)
            cc = combine(c,d,alpha) + [zero]
            dd = [zero] + combine(d,c,alpha)
            visit(aa,bb,cc,dd,prefix+[coeff],radius*(1-alpha**2))

    visit([zero,zero], [one,-p], [p,-one], [zero,zero], [], 1/p)
    return counts


if __name__ == '__main__':
    ctx.prec = 6000
    p = reciprocal_interval()
    assert Ball('2.7899') < 1/p < Ball('2.7900')
    assert 3 < p + 1/p < 4
    counts = enumerate_prefixes(p)
    print('Nonempty prefix lengths and counts')
    print(sorted(counts.items()))
    print('Total nodes', sum(counts.values()), 'maximum length', max(counts))
