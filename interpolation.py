"""Certify a one-dimensional rational space of fitted order-33, degree-ten relations."""
from argparse import ArgumentParser
from hashlib import sha256
from pathlib import Path
import json

from flint import nmod_mat, fmpz_poly


def verify(benchmark, certificate):
    assert sha256(benchmark.read_bytes()).hexdigest() == "1ab61b146a54543bbb665708c7c618e24179bf8f4bf861280d69dbd638884956"
    values = dict(tuple(map(int, line.split())) for line in benchmark.read_text().splitlines() if line.strip())
    prime = 1000000007
    rows = []
    polys = [fmpz_poly(row) for row in json.loads(certificate.read_text())]
    assert len(polys) == 34 and max(p.degree() for p in polys) == 10
    for n in range(1, 375):
        powers = [pow(n,k,prime) for k in range(11)]
        rows.append([values[n+j]%prime*v%prime for j in range(34) for v in powers])
        assert sum(p(n)*values[n+j] for j,p in enumerate(polys)) == 0
    rank = nmod_mat(rows,prime).rank()
    assert rank == 373
    print(f"Rank {rank} modulo {prime}, with a nonzero exact null vector among 374 columns.")


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("benchmark", type=Path)
    parser.add_argument("certificate", type=Path)
    args = parser.parse_args()
    verify(args.benchmark, args.certificate)
