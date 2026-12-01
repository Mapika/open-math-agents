"""Count A110128 over the integers using contiguous interval transforms.

Usage: python exact.py LAST output.txt [--jobs N]
Requires python-flint. No conjectured recurrence or b-file is used.
"""
from argparse import ArgumentParser
from math import factorial
from multiprocessing import Pool
from pathlib import Path
import sys

from flint import fmpz_poly


def block_table(last):
    # B[d][i] = [z^d] F(z)^i where F=z(1-z)/(1+z).
    blocks = [[0] * (last + 1) for _ in range(last + 1)]
    blocks[0][0] = 1
    for d in range(1, last + 1):
        for i in range(1, d + 1):
            blocks[d][i] = blocks[d-1][i-1] - blocks[d-1][i]
            if d >= 2:
                blocks[d][i] -= blocks[d-2][i-1]
    return blocks


def theta(series):
    # theta = (F/F') d/dz. The denominator of F/F' is 1-2z-z².
    result = [0] * len(series)
    for k in range(1, len(series)):
        result[k] = k*series[k] + 2*result[k-1]
        if k >= 2:
            result[k] += result[k-2] - (k-2)*series[k-2]
    return result


def setup(last):
    global half, blocks, facts, starting
    half = last // 2
    blocks = block_table(half + 1)
    facts = [factorial(i) for i in range(half + 2)]
    base = [sum(bw*fac for bw, fac in zip(row, facts)) for row in blocks]
    starting = []
    for i in range(half + 2):
        width = min(half + 1, half + 2 - i)
        base = base[:width]
        starting.append(base)
        if i < half + 1:
            deriv = theta(base)
            assert all(v % (i+1) == 0 for v in deriv)
            base = [u + v//(i+1) for u, v in zip(base, deriv)]


def row_sums(i):
    # i >= l. The earliest possible near-side length d is i-1 (odd parity).
    start = max(i-1, 0)
    width = half-start+1
    series = starting[i]
    even = fmpz_poly([])
    odd = fmpz_poly([])
    for l in range(i+1):
        far = fmpz_poly([v*v for v in series])
        ev = []
        od = []
        for d in range(start, half+1):
            a, b = blocks[d][i], blocks[d][l]
            if i == l:
                ev.append(a*b)
                od.append(blocks[d+1][i]*b)
            else:
                ev.append(2*a*b)
                od.append(blocks[d+1][i]*b + blocks[d+1][l]*a)
        scale = facts[i] // facts[l]
        even += (fmpz_poly(ev)*far).truncate(width)*scale
        odd += (fmpz_poly(od)*far).truncate(width)*scale
        if l < i:
            series = [(l+1)*v + w for v, w in zip(series, theta(series))]
    return start, [int(even[k]) for k in range(width)], [int(odd[k]) for k in range(width)]


def enumerate_counts(last, jobs):
    total = [0] * (last + 1)
    with Pool(jobs, initializer=setup, initargs=(last,)) as pool:
        for start, ev, od in pool.imap_unordered(row_sums, range(last//2+2)):
            for k, (a, b) in enumerate(zip(ev, od)):
                n = 2*(k+start)
                total[n] += a
                if n < last:
                    total[n+1] += b
    return total


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("last", type=int)
    parser.add_argument("output", type=Path)
    parser.add_argument("--jobs", type=int, default=1)
    args = parser.parse_args()
    if args.last < 0 or args.jobs < 1:
        parser.error("LAST must be nonnegative and jobs must be positive")
    if hasattr(sys, "set_int_max_str_digits"):
        sys.set_int_max_str_digits(0)
    numbers = enumerate_counts(args.last, args.jobs)
    args.output.write_text("".join(f"{n} {a}\n" for n,a in enumerate(numbers)))
