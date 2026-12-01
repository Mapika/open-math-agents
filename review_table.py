"""Audit the modular criterion independently against Matsuo's 0..600 table.

Usage: python3 review_table.py statements/oeis-a110128.lean b110128.txt
The data file is https://oeis.org/A110128/b110128.txt.
"""
from argparse import ArgumentParser
from hashlib import sha256
from math import isqrt, prod
from pathlib import Path
import re


def audit(statement, bfile):
    assert sha256(statement.read_bytes()).hexdigest() == "446273dab05bd3f0894a17d71dc89af101144e58b3685c59ebb4cb06dc019ace"
    assert sha256(bfile.read_bytes()).hexdigest() == "1ab61b146a54543bbb665708c7c618e24179bf8f4bf861280d69dbd638884956"
    values = dict(tuple(map(int, row.split())) for row in bfile.read_text().splitlines() if row.strip())
    assert sorted(values) == list(range(601))
    source = statement.read_text().split("def coefficients :", 1)[1].split("| _ => []", 1)[0]
    rows = {}
    for entry in source.split("|")[1:]:
        index, coeffs = entry.split("=>")
        rows[int(index)] = list(map(int, re.findall(r"-?\d+", coeffs)))[::-1]
    assert sorted(rows) == list(range(25))
    for n in range(1, 577):
        powers = [n**e for e in range(max(map(len, rows.values())))]
        residual = sum(values[n+j]*sum(c*p for c,p in zip(poly,powers)) for j,poly in rows.items())
        assert residual == 0, (n, residual)
    primes = [p for p in range(2, 90) if all(p % d for d in range(2, isqrt(p)+1))]
    total = 0
    for p in primes:
        assert 6*p-1+24 <= 600
        for n in range(2*p, 601-4*p):
            assert (values[n+4*p]-2*values[n+2*p]+values[n]) % p == 0, (n, p)
            total += 1
    print(f"576 exact residuals, {total} second differences, {len(primes)} primes, product {prod(primes)}")


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("statement", type=Path)
    parser.add_argument("bfile", type=Path)
    args = parser.parse_args()
    audit(args.statement, args.bfile)
