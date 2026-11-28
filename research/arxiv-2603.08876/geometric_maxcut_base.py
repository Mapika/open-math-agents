"""Exact finite-hull certificate for the geometric Max-Cut induction.

Run with python-flint and sympy. Each interpolation certificate is verified on
a whole interval of q using irreducible factorization over Z and rational real
root isolation. Real roots at which a winning prefix changes follow by limits.
"""
from fractions import Fraction
from functools import lru_cache
import sys

from flint import fmpz_poly
from sympy import Poly, Rational, Symbol

X = Symbol("X")
QMIN, QMAX = Fraction(4, 5), Fraction(1)


def key(p):
    return tuple(map(int, p.coeffs()))


def rational(x):
    return Fraction(int(x.p), int(x.q))


@lru_cache(None)
def roots_of_factor(coeffs):
    pol = Poly.from_list(list(reversed(coeffs)), gens=X, domain="ZZ")
    brackets = pol.intervals(eps=Rational(1, 10**18), inf=Rational(4, 5), sup=1)
    ans = []
    for (lo, hi), multiplicity in brackets:
        assert multiplicity == 1
        a, b = rational(lo), rational(hi)
        if a == b and a in (QMIN, QMAX):
            continue
        assert QMIN < a <= b < QMAX, (coeffs, a, b)
        ans.append((a, b, coeffs, len(ans)))
    return tuple(ans)


@lru_cache(None)
def roots(coeffs):
    if len(coeffs) <= 1:
        return ()
    factors = fmpz_poly(list(coeffs)).factor()[1]
    return tuple(r for f, _ in factors for r in roots_of_factor(key(f)))


def point(n, mask):
    x = fmpz_poly([(mask >> j) & 1 for j in range(n)])
    w = fmpz_poly([((mask >> i) ^ (mask >> j)) & 1
                   for i in range(n) for j in range(i+1, n)])
    return x, w


@lru_cache(None)
def scale_at(q, degree):
    a, b = q.numerator, q.denominator
    return tuple(a**k * b**(degree-k) for k in range(degree+1))


def evaluate(p, scale):
    return sum(int(v)*s for v, s in zip(p.coeffs(), scale))


def certify(n, all_words=False):
    all_bits = (1 << n) - 1
    pref = [point(n, (1 << h)-1) for h in range(n//2+1)]
    gen = []
    for h, (x, w) in enumerate(pref):
        eligibility = [w-prev for _, prev in pref[:h]]
        gen.append((x, w, eligibility))
        gen.append((point(n, all_bits ^ ((1 << h)-1))[0], w, eligibility))
    if n == 7 or all_words:
        masks = range(1 << (n-1))  # use complement symmetry
    else:
        # Condition on the first sign. A lower-length hull point is a prefix
        # or its complement. Each choice extends by an affine map on (x,w).
        masks = {((1 << h)-1) << 1 | s
                 for h in range((n-1)//2+1) for s in (0, 1)}
    intervals = 0
    domain = ((QMIN, QMIN, (), 0), (QMAX, QMAX, (), 1))
    for mask in masks:
        xp, wp = point(n, mask)
        cache = {}
        stack = [domain]
        while stack:
            left, right = stack.pop()
            assert left[1] < right[0], (left, right)
            q = (left[1] + right[0])/2
            # A single unintended event at this sample is handled by moving
            # the sample; every implemented certificate is valid on an open set.
            for attempt in range(100):
                sx = scale_at(q, n-1)
                sw = scale_at(q, n*(n-1)//2-1)
                x, w = evaluate(xp, sx), evaluate(wp, sw)
                values = [(evaluate(p, sx), evaluate(v, sw)) for p, v, _ in gen]
                active = [i for i, (_, _, cond) in enumerate(gen)
                          if all(evaluate(v, sw) >= 0 for v in cond)]
                identical = next((i for i in active if xp == gen[i][0] and wp == gen[i][1]), None)
                if identical is not None:
                    conds = gen[identical][2]
                else:
                    good = []
                    for i in active:
                        x1,y1 = values[i]
                        if x1 > x:
                            continue
                        for j in active:
                            x2,y2 = values[j]
                            if x2 < x or x2 <= x1:
                                continue
                            gap = (y1-w)*(x2-x)+(y2-w)*(x-x1)
                            if gap >= 0:
                                good.append((Fraction(gap, x2-x1), i, j))
                    if not good:
                        raise AssertionError((n, mask, q, "hull fails"))
                    _,i,j = max(good)
                    if (i,j) not in cache:
                        xl,wl,el = gen[i]
                        xr,wr,er = gen[j]
                        gap = (wl-wp)*(xr-xp)+(wr-wp)*(xp-xl)
                        cache[i,j] = el+er+[xp-xl,xr-xp,xr-xl,gap]
                    conds = cache[i,j]
                nearest_left, nearest_right = left, right
                sample_in_bracket = False
                for poly in conds:
                    for root in roots(key(poly)):
                        lo, hi = root[:2]
                        if hi <= left[1] or lo >= right[0]:
                            continue
                        if lo <= q <= hi:
                            sample_in_bracket = True
                            break
                        if hi < q and hi > nearest_left[1]:
                            nearest_left = root
                        if lo > q and lo < nearest_right[0]:
                            nearest_right = root
                    if sample_in_bracket:
                        break
                if not sample_in_bracket:
                    break
                q = (q + right[0])/2
            else:
                raise AssertionError("could not find a regular rational sample")
            # Distinct irreducible roots' isolating intervals must not overlap:
            # otherwise a separate rational cell could have been skipped.
            for p in conds:
                for rr in roots(key(p)):
                    for edge in (left, right, nearest_left, nearest_right):
                        assert rr == edge or rr[1] < edge[0] or rr[0] > edge[1], (rr, edge)
            if nearest_left != left:
                stack.append((left, nearest_left))
            if nearest_right != right:
                stack.append((nearest_right, right))
            intervals += 1
    print(f"n={n}: {len(masks)} words up to symmetry/induction; {intervals} certified open intervals", flush=True)


if __name__ == "__main__":
    for n in range(7, 12):
        certify(n, "--exhaustive" in sys.argv)
