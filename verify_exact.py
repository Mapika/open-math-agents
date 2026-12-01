"""Check an independently enumerated integer table against the registered recurrence."""
from argparse import ArgumentParser
from hashlib import sha256
from pathlib import Path
import sys

from flint import fmpz_poly
from modular import coefficients


def read_counts(path):
    counts = []
    for line in path.read_text().splitlines():
        if line.strip():
            n, value = map(int, line.split())
            if n != len(counts):
                raise ValueError(f"missing or out-of-order index {n} in {path}")
            counts.append(value)
    return counts


def verify(statement, table, benchmark):
    if sha256(statement.read_bytes()).hexdigest() != "446273dab05bd3f0894a17d71dc89af101144e58b3685c59ebb4cb06dc019ace":
        raise ValueError("unexpected registered statement")
    if sha256(benchmark.read_bytes()).hexdigest() != "1ab61b146a54543bbb665708c7c618e24179bf8f4bf861280d69dbd638884956":
        raise ValueError("unexpected benchmark table")
    counts = read_counts(table)
    previous = read_counts(benchmark)
    if counts[:len(previous)] != previous:
        raise ValueError("benchmark count mismatch")
    polys = [fmpz_poly(row[::-1]) for row in coefficients(statement)]
    stop = len(counts) - len(polys)
    for n in range(1, stop + 1):
        if sum(p(n)*counts[n+j] for j,p in enumerate(polys)) != 0:
            raise ValueError(f"nonzero integer residual at {n}")
    degree = max(p.degree() for p in polys)
    k = (stop - 2*degree + 1)//6
    print(f"Exact counts 0..{len(counts)-1}; exact residual zero for starts 1..{stop}; "
          f"{len(counts)-len(previous)} counts past benchmark. Factorial criterion K={k}.")
    print(f"Table SHA-256 {sha256(table.read_bytes()).hexdigest()}")


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("statement", type=Path)
    parser.add_argument("table", type=Path)
    parser.add_argument("benchmark", type=Path)
    args = parser.parse_args()
    if hasattr(sys, "set_int_max_str_digits"):
        sys.set_int_max_str_digits(0)
    verify(args.statement, args.table, args.benchmark)
