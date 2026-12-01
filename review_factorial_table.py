"""Verify the registered residual modulo K! using an exact table through 6K-1.

Usage: python review_factorial_table.py registered.lean exact-table.txt K
The two parity polynomials of factorial.md extend the counts past the table.
"""
import argparse
import ast
from hashlib import sha256
from math import factorial
from pathlib import Path
import re
import sys


def verify(statement, table, k):
    if k < 2:
        raise ValueError("K must be at least two")
    if sha256(statement.read_bytes()).hexdigest() != "446273dab05bd3f0894a17d71dc89af101144e58b3685c59ebb4cb06dc019ace":
        raise ValueError("unexpected registered statement")
    matches = re.findall(r"\| (\d+) => (\[[^]]+\])", statement.read_text())
    assert [int(j) for j, _ in matches] == list(range(25))
    polynomials = [ast.literal_eval(row)[::-1] for _, row in matches]
    degree = max(map(len, polynomials)) - 1
    order = len(polynomials) - 1
    assert (degree, order) == (64, 24)

    modulus = factorial(k)
    observed = []
    for line in table.read_text().splitlines():
        if line.strip():
            index, count = map(int, line.split())
            assert index == len(observed)
            observed.append(count % modulus)
    if len(observed) < 6*k:
        raise ValueError("need counts up to index 6K-1")

    final_start = 6*k + 2*degree - 1
    final_count = final_start + order
    counts = observed[:6*k] + [0]*(final_count + 1 - 6*k)
    for parity in range(2):
        # Backward differences at the right endpoint of 2K consecutive
        # samples. The next difference of order 2K is identically zero.
        layer = counts[2*k+parity:6*k:2]
        assert len(layer) == 2*k
        tail = []
        while layer:
            tail.append(layer[-1])
            layer = [(b-a) % modulus for a, b in zip(layer, layer[1:])]
        for n in range(6*k+parity, final_count+1, 2):
            for j in range(len(tail)-2, -1, -1):
                tail[j] = (tail[j] + tail[j+1]) % modulus
            counts[n] = tail[0]
    overlap = min(len(counts), len(observed))
    assert counts[:overlap] == observed[:overlap]

    for n in range(1, final_start+1):
        powers = [n**i for i in range(degree+1)]
        residual = sum(counts[n+j] * sum(c*v for c, v in zip(row, powers))
                       for j, row in enumerate(polynomials))
        if residual % modulus:
            raise ValueError(f"nonzero residual modulo {k}! at {n}")
    print(f"Used exact counts through {6*k-1}, extended modulo {k}! through {final_count}.")
    print(f"Matched {overlap-6*k} held-out counts and verified residuals at 1..{final_start}.")
    print(f"Exact table SHA-256 {sha256(table.read_bytes()).hexdigest()}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("statement", type=Path)
    parser.add_argument("table", type=Path)
    parser.add_argument("k", type=int)
    args = parser.parse_args()
    if hasattr(sys, "set_int_max_str_digits"):
        sys.set_int_max_str_digits(0)
    verify(args.statement, args.table, args.k)
