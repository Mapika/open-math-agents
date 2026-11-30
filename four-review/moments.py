"""Independent Toeplitz moment tree for the strict upper-rounding S(4,15)."""
import argparse
from collections import Counter
from multiprocessing import Pool
from flint import arb, ctx


def reciprocal_cell():
    a, b = 4, 15
    for _ in range(6000):
        a, b = b, 1 + divmod(b*b, a)[0]
    scale = 2**9600
    low = a*scale//(b+1)
    high = -((-a*scale)//b)
    assert high == low + 1
    return low, high, scale


CELL = reciprocal_cell()


def tree(forced, stop=None):
    low, high, scale = CELL
    p = arb(low).union(arb(high))/scale
    assert arb('3.8115') < 1/p < arb('3.8116')
    assert 4 < p + 1/p < 5
    counts = Counter()
    frontier = []
    initial = forced[0]
    assert initial in (2, 3) and p*initial < 1
    m0 = 1/(1-p*initial)
    slope = m0*m0*p

    def cross(a, b):
        return sum((u*v for u,v in zip(a, reversed(b))), arb(0))

    def visit(prefix, g, moments, weights, var):
        n = len(g)
        assert n < 512
        if n >= len(forced):
            if n == stop:
                frontier.append(prefix)
                return
            counts[n] += 1
        if not var > 0:
            raise ArithmeticError
        pred = cross(weights, moments)
        base = p*g[-1] - prefix[-1]
        intercept = m0*(m0*base + cross(g[1:], moments))
        lo = int(((pred-var-intercept)/slope).lower().ceil().unique_fmpz())
        hi = int(((pred+var-intercept)/slope).upper().floor().unique_fmpz())
        if n < len(forced):
            assert lo <= forced[n] <= hi
            lo = hi = forced[n]
        if hi-lo>12:
            raise ArithmeticError
        for k in range(lo, hi+1):
            next_c = intercept+slope*k
            ref = (next_c-pred)/var
            if abs(ref)>1:
                continue
            if not abs(ref)<1:
                raise ArithmeticError
            new_weights = [u-ref*v for u,v in zip(weights,reversed(weights))]
            visit(prefix+(k,), g+[p*k+base], moments+[next_c], new_weights+[ref],
                  var*(1-ref*ref))

    visit((initial,), [p*initial], [], [], (1+p*initial)*m0)
    return counts, frontier


def worker(forced):
    for precision in (900,1800,3600,7200,12000):
        ctx.prec = precision
        try:
            return tree(forced)[0], precision
        except (ArithmeticError, ValueError, TypeError):
            if precision == 12000:
                raise


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('norm', type=int, choices=(2,3))
    parser.add_argument('--split', type=int, default=8)
    parser.add_argument('--workers', type=int, default=40)
    args = parser.parse_args()
    ctx.prec = 900
    counts, jobs = tree((args.norm,), args.split)
    counts[0] = 1
    print('Norm',args.norm,'jobs',len(jobs),'dyadic cell width 2^-9600', flush=True)
    precisions = Counter()
    with Pool(min(args.workers,len(jobs))) as pool:
        for i,(subcounts,precision) in enumerate(pool.imap_unordered(worker,jobs),1):
            counts.update(subcounts)
            precisions[precision] += 1
            if i%100==0 or i==len(jobs):
                print('Finished',i,'nodes',sum(counts.values()),'maximum',max(counts),flush=True)
    print(sorted(counts.items()))
    print('Precisions',sorted(precisions.items()))
