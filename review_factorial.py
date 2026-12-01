"""Audit the 100! congruence using Matsuo's independently enumerated table.

Usage: python review_factorial.py statement.lean b110128.txt [--compare dump]
The optional dump is the output of factorial.py --dump.
"""
import argparse
import re
from hashlib import sha256
from math import comb, factorial
from pathlib import Path


def read_counts(path):
    pairs = [tuple(map(int, row.split())) for row in path.read_text().splitlines() if row.strip()]
    assert [index for index, value in pairs] == list(range(len(pairs)))
    return [value for index, value in pairs]


def audit(statement, bfile, compare):
    assert sha256(statement.read_bytes()).hexdigest() == "446273dab05bd3f0894a17d71dc89af101144e58b3685c59ebb4cb06dc019ace"
    assert sha256(bfile.read_bytes()).hexdigest() == "1ab61b146a54543bbb665708c7c618e24179bf8f4bf861280d69dbd638884956"
    table = read_counts(bfile)
    assert len(table) == 601
    modulus = factorial(100)
    counts = [value % modulus for value in table[:200]] + [0] * 552
    for parity in range(2):
        diff = table[200+parity:600:2]
        assert len(diff) == 200
        newton = []
        while diff:
            newton.append(diff[0] % modulus)
            diff = [b-a for a, b in zip(diff, diff[1:])]
        for n in range(200+parity, 752, 2):
            step = n//2-100
            counts[n] = sum(c*comb(step, k) for k, c in enumerate(newton)) % modulus
    assert all(value % modulus == counts[n] for n, value in enumerate(table))
    if compare is not None:
        assert counts == read_counts(compare)
    definition = statement.read_text().split("def coefficients :", 1)[1].split("| _ => []", 1)[0]
    polynomials = {}
    for arm in definition.split("|")[1:]:
        shift, coefficients = arm.split("=>")
        polynomials[int(shift)] = list(map(int, re.findall(r"-?\d+", coefficients)))[::-1]
    assert sorted(polynomials) == list(range(25))
    assert max(map(len, polynomials.values())) == 65
    for n in range(1, 728):
        powers = [n**k for k in range(65)]
        residual = sum(counts[n+j] * sum(c*x for c, x in zip(row, powers))
                       for j, row in polynomials.items())
        assert residual % modulus == 0, (n, residual % modulus)
    print("Predicted the held-out a(600) modulo 100! and verified all 727 residuals.")
    if compare is not None:
        print("All 752 reconstructed counts agree with the separate dump.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("statement", type=Path)
    parser.add_argument("bfile", type=Path)
    parser.add_argument("--compare", type=Path)
    args = parser.parse_args()
    audit(args.statement, args.bfile, args.compare)
