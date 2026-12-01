"""Verify Kauers's A110128 operator modulo primes using parity-path partitions.

Usage: python3 modular.py /path/to/statements/oeis-a110128.lean [prime ...]
NumPy matrices use signed 64-bit integer arithmetic. See modular.md.
"""
import argparse
from hashlib import sha256
from math import factorial, isqrt
from pathlib import Path
import re

import numpy as np


def coefficients(statement):
    raw = statement.read_bytes()
    assert sha256(raw).hexdigest() == "446273dab05bd3f0894a17d71dc89af101144e58b3685c59ebb4cb06dc019ace"
    rows = re.findall(r"\| (\d+) => \[([^\]]+)\]", raw.decode())
    assert [int(j) for j, _ in rows] == list(range(25))
    return [[int(c) for c in re.findall(r"-?\d+", row)] for _, row in rows]


def block_table(last, p):
    # (1+z) B_k(z) = (z-z²) B_{k-1}(z), with B_0(z)=1.
    table = np.zeros((last + 1, p), dtype=np.int64)
    table[0, 0] = 1
    for length in range(1, last + 1):
        previous = table[length - 2, :-1] if length >= 2 else 0
        table[length, 1:] = (table[length-1, :-1] - previous - table[length-1, 1:]) % p
    return table


def permutation_counts(last, p):
    h = last // 2
    table = block_table(h + 1, p)
    f = np.array([factorial(k) % p if k < p else 0 for k in range(2*p)], dtype=np.int64)
    inv = np.array([pow(int(x), -1, p) for x in f[:p]], dtype=np.int64)
    indices = np.arange(p)
    j, k = np.meshgrid(indices, indices, indexing="ij")
    j, k = j.ravel(), k.ravel()
    length = table[:h+1]
    across = (length[:, j] * length[:, k] % p).T
    # The product evaluated below has four factorials and four inverses.
    # Intermediate values are reduced in pairs; all dot products fit int64.
    assert p**8 < 2**63 and (h+1) * p**2 < 2**63
    values = np.zeros(last + 1, dtype=np.int64)
    for i in indices:
        # Keep only margins < p. Any larger margin forces a factor of p.
        common = f[i+j] * f[i+k] % p * inv[i] % p * inv[j] % p * inv[k] % p
        ell = indices[:, None]
        weights = common * (f[ell+j] * f[ell+k] % p) % p * inv[ell] % p
        weighted = ((weights @ across) % p).T
        for parity in (0, 1):
            # For fixed h'=b+d, lengths in the four cells are d+parity,b,b,d.
            side = (table[parity:parity+h+1, i, None] * length) % p
            grid = (side @ weighted.T) % p
            for half in range((last-parity)//2 + 1):
                values[2*half+parity] += grid[:half+1, :half+1][:, ::-1].trace()
    return values % p


def check(p, rows):
    if not (2 <= p and all(p % q for q in range(2, isqrt(p)+1))):
        raise ValueError(f"{p} must be prime")
    stop = 6*p-1
    vals = permutation_counts(stop+24, p)
    effective = 0
    for n in range(1, stop+1):
        weights = []
        for row in rows:
            a = 0
            for coefficient in row:
                a = (a*n+coefficient) % p
            weights.append(a)
        effective += any(weights)
        assert sum(c*int(vals[n+j]) for j,c in enumerate(weights)) % p == 0, (n,p)
    print(f"p={p}: verified starts 1..{stop}; {effective} with a nonzero coefficient modulo p", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("statement", type=Path)
    parser.add_argument("primes", type=int, nargs="*", default=[2,3,5,7,11,13,17,19,23,29,31])
    args = parser.parse_args()
    rows = coefficients(args.statement)
    for prime in args.primes:
        check(prime, rows)
