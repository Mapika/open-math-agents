"""Audit literal A110128 counts, residuals, and an independent modular contraction.

Usage: python review_exact.py registered.lean exact-table.txt b110128.txt
Requires NumPy. The last file is Matsuo's 0..600 benchmark from OEIS.
"""
from argparse import ArgumentParser
from hashlib import sha256
from itertools import permutations
from math import factorial
from pathlib import Path
import re
import sys

import numpy as np


def read_table(path):
    values = []
    for line in path.read_text().splitlines():
        if line.strip():
            index, count = map(int, line.split())
            assert index == len(values)
            values.append(count)
    return values


def audit_mod_101(values):
    # Write M as the product of row factorials and column multinomials
    # (or conversely). Any margin >= p makes the whole multiplicity vanish.
    # After this cutoff, all four individual cell factorials are invertible.
    p = 101
    half = (len(values) - 1) // 2
    B = np.zeros((half + 2, p), dtype=np.int64)
    B[0, 0] = 1
    weights = np.array([0, 1] + [2*(-1)**(d-1) for d in range(2, half+2)],
                       dtype=np.int64)
    for i in range(1, p):
        B[:, i] = np.convolve(B[:, i-1], weights)[:half+2] % p

    # H_ij = (i+j)!, inv_i = 1/i!. For fixed b the sum over the two
    # off-diagonal cells gives (H diag(B_b * inv) H^T)_il squared.
    H = np.array([[factorial(i+j) % p if i+j < p else 0 for j in range(p)]
                  for i in range(p)], dtype=np.int64)
    inv = np.array([pow(factorial(i), -1, p) for i in range(p)], dtype=np.int64)
    even = B[:, None, :] * B[:, :, None] % p
    odd = B[1:, :, None] * B[:-1, None, :] % p
    counts = np.zeros((2, half+1), dtype=np.int64)
    for b in range(half+1):
        T = (H * (B[b] * inv % p)) @ H.T % p
        scale = T*T*inv[:, None]*inv[None, :] % p
        width = half-b+1
        for e, diagonal in enumerate((even, odd)):
            contribution = np.einsum("dij,ij->d", diagonal[:width], scale)
            counts[e, b:] = (counts[e, b:] + contribution) % p
    for e in range(2):
        expected = [v % p for v in values[e::2]]
        assert np.array_equal(counts[e, :len(expected)], expected)


def audit(statement, table, benchmark):
    assert sha256(statement.read_bytes()).hexdigest() == "446273dab05bd3f0894a17d71dc89af101144e58b3685c59ebb4cb06dc019ace"
    assert sha256(benchmark.read_bytes()).hexdigest() == "1ab61b146a54543bbb665708c7c618e24179bf8f4bf861280d69dbd638884956"
    values = read_table(table)
    assert values[:601] == read_table(benchmark)
    for n in range(10):
        literal = sum(all(abs(pi[i]-pi[i+2]) != 2 for i in range(n-2))
                      for pi in permutations(range(n)))
        assert literal == values[n]

    body = statement.read_text().split("def coefficients :", 1)[1].split("| _ => []", 1)[0]
    polynomials = []
    for entry in body.split("|")[1:]:
        shift, coefficients = entry.split("=>")
        assert int(shift) == len(polynomials)
        polynomials.append(list(map(int, re.findall(r"-?\d+", coefficients)))[::-1])
    assert len(polynomials) == 25 and max(map(len, polynomials)) == 65
    for n in range(1, len(values)-24):
        powers = [n**k for k in range(65)]
        residual = sum(values[n+j]*sum(c*v for c, v in zip(poly, powers))
                       for j, poly in enumerate(polynomials))
        assert residual == 0, n
    audit_mod_101(values)
    print(f"Literal n=0..9, benchmark n=0..600, exact residuals n=1..{len(values)-25}")
    print(f"Independent four-cell contraction modulo 101 agrees at n=0..{len(values)-1}")


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    for arg in ("statement", "table", "benchmark"):
        parser.add_argument(arg, type=Path)
    args = parser.parse_args()
    if hasattr(sys, "set_int_max_str_digits"):
        sys.set_int_max_str_digits(0)
    audit(args.statement, args.table, args.benchmark)
