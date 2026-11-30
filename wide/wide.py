"""Finite Taylor test over a rational interval of reciprocal Pisot candidates."""
from fractions import Fraction
from pathlib import Path
import sys
from flint import arb as B, ctx, fmpq
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'tree'))
import certificate

center = Fraction("0.358434470241931315304764921308293085121898046")
delta = Fraction(1,10**45)
slack = Fraction(1,10**10)
length = 68
assert 100*delta*3**length < slack
a,b=3,8
for n in range(104):
    k,r=divmod(b*b,a)
    assert r>0
    a,b=b,k+1
assert center-delta < Fraction(a,b+1) <= Fraction(a,b) < center+delta
assert Fraction(7,20)<center-delta<center+delta<Fraction(9,25)
assert 3<center+delta+1/(center+delta)<center-delta+1/(center-delta)<4
ctx.prec=4200
def ball(x):
    return B(fmpq(x.numerator,x.denominator))
c=ball(center)
s=ball(slack)
from collections import Counter
def relaxed(p, s):
    zero, one = B(0), B(1)
    counts = Counter()

    def visit(a, b, c, d, prefix, radius):
        n = len(prefix)
        assert n < length and radius > 0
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
            aa = certificate.combine(a,b,alpha) + [zero]
            bb = [zero] + certificate.combine(b,a,alpha)
            cc = certificate.combine(c,d,alpha) + [zero]
            dd = [zero] + certificate.combine(d,c,alpha)
            visit(aa,bb,cc,dd,prefix+[coeff],radius*(1-alpha**2))

    visit([zero,zero], [(1+s),-(1+s)*p], [p,-one], [zero,zero], [], (1+s)/p)
    return counts



counts=relaxed(c,s)
print(sum(counts.values()), max(counts), "longest prefix")
