"""All-index verification of Kauers's A110128 recurrence modulo K! (python-flint).

Usage: python factorial.py statements/oeis-a110128.lean K [--dump path]
The proof of the bound and the contraction is in factorial.md.
"""
import argparse
from math import comb, factorial
from pathlib import Path

from flint import fmpz_mod_ctx, fmpz_mod_mat, fmpz_mod_poly_ctx
from modular import coefficients


def counts(last, cutoff):
    modulus = factorial(cutoff)
    ctx = fmpz_mod_ctx(modulus)
    poly = fmpz_mod_poly_ctx(modulus)
    h = last // 2
    facts = [factorial(i) for i in range(cutoff)]
    blocks = [[0] * cutoff for _ in range(h+2)]
    blocks[0][0] = 1
    for b in range(1, h+2):
        for j in range(1, min(cutoff, b+1)):
            lower = blocks[b-2][j-1] if b >= 2 else 0
            blocks[b][j] = (blocks[b-1][j-1] - lower - blocks[b-1][j]) % modulus
    even, odd = poly.zero(), poly.zero()
    for i in range(cutoff):
        length = cutoff-i
        basis = fmpz_mod_mat([row[:length] for row in blocks[:h+1]], ctx)
        weights = fmpz_mod_mat([[comb(i+j,i)*facts[l+j] for l in range(i+1)]
                                for j in range(length)], ctx)
        transformed = (basis * weights).transpose().table()
        for l, row in enumerate(transformed):
            ratio = facts[i] // facts[l]
            v = poly([int(x)**2 * ratio % modulus for x in row])
            e = [r[i]*r[l] % modulus for r in blocks[:h+1]]
            if i == l:
                o = [blocks[d+1][i]*blocks[d][l] % modulus for d in range(h+1)]
            else:
                e = [2*x % modulus for x in e]
                o = [(blocks[d+1][i]*blocks[d][l] + blocks[d+1][l]*blocks[d][i]) % modulus
                     for d in range(h+1)]
            even += poly(e).mul_low(v, h+1)
            odd += poly(o).mul_low(v, h+1)
    return [int((odd if n % 2 else even)[n//2]) for n in range(last+1)]


def verify(statement, cutoff, dump):
    if cutoff < 2:
        raise ValueError("the cutoff must be at least two")
    polynomials = coefficients(statement)
    degree = max(len(row)-1 for row in polynomials)
    order = len(polynomials)-1
    stop = 6*cutoff+2*degree-1
    modulus = factorial(cutoff)
    a = counts(stop+order, cutoff)
    for n in range(1,stop+1):
        residual = 0
        for j,row in enumerate(polynomials):
            c = 0
            for entry in row:
                c = (c*n+entry) % modulus
            residual += c*a[n+j]
        assert residual % modulus == 0, (n, residual % modulus)
    if dump is not None:
        dump.write_text(''.join(f'{n} {v}\n' for n,v in enumerate(a)))
    print(f"K={cutoff}, degree={degree}, order={order}, starts=1..{stop}, last term={len(a)-1}")
    print(f"All residuals vanish modulo {cutoff}! ({len(str(modulus))} digits).")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("statement", type=Path)
    parser.add_argument("cutoff", type=int)
    parser.add_argument("--dump", type=Path)
    args = parser.parse_args()
    verify(args.statement, args.cutoff, args.dump)
