"""Directed Schur test for each nonunit norm in the S(4,15) ratio interval."""
from collections import Counter
import argparse
from multiprocessing import Pool
from flint import arb as Ball, arb_poly as Poly, ctx, fmpz


def reciprocal_interval():
    a, b = fmpz(4), fmpz(15)
    for _ in range(6000):
        a, b = b, b*b//a + 1
    return (Ball(a)/(b+1)).union(Ball(a)/b)


def traverse(norm, fixed, split, precision):
    ctx.prec = precision
    p = reciprocal_interval()
    assert Ball('3.8115') < 1/p < Ball('3.8116') and 4 < p + 1/p < 5
    counts, jobs = Counter(), []
    def visit(a,b,c,d,series,prefix,radius):
        n = len(prefix)
        assert n < 128 and radius > 0
        if n == split:
            jobs.append(prefix)
            return
        if n >= len(fixed):
            counts[n] += 1
        center = (a[n] - (c*series)[n])/p
        lo = int((center-radius).lower().ceil().unique_fmpz())
        hi = int((center+radius).upper().floor().unique_fmpz())
        if n == 0:
            lo,hi = max(lo,norm),min(hi,norm)
        if n < len(fixed):
            value = fixed[n]
            assert lo <= value <= hi
            lo = hi = value
        for value in range(lo,hi+1):
            t = (value-center)/radius
            if abs(t)>1:
                assert n >= len(fixed)
                continue
            assert abs(t)<1
            next_series = Poly(series)
            next_series[n] = value
            visit(a+t*b,(b+t*a).left_shift(1),c+t*d,(d+t*c).left_shift(1),
                  next_series, prefix+(value,), radius*(1-t*t))
    x=Poly([0,1])
    visit(Poly([]),1-p*x,Poly([p,-1]),Poly([]),Poly([]),(),1/p)
    return counts,jobs


def check_subtree(job):
    norm,fixed=job
    for precision in (1024, 3072, 8192, 16000):
        try:return traverse(norm,fixed,None,precision)[0]
        except (AssertionError,ValueError,TypeError):
            if precision==16000:raise


def verify(norm,workers):
    counts,jobs=traverse(norm,(),10,1024)
    assert len(set(jobs))==len(jobs)
    with Pool(min(workers,len(jobs))) as pool:
        for report in pool.imap_unordered(check_subtree,[(norm,f) for f in jobs]):
            counts.update(report)
    print('norm',norm,'node counts',sorted(counts.items()))
    print('norm',norm,'total',sum(counts.values()),'maximum length',max(counts),flush=True)
    return counts


if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('--workers',type=int,default=16)
    args=parser.parse_args()
    for norm in (3,2):
        result=verify(norm,args.workers)
        assert (sum(result.values()),max(result))=={3:(351,59),2:(1241293,106)}[norm]
