"""Verify the exact order-33 reduction by polynomial right division and positive-index uniqueness."""
from argparse import ArgumentParser
from pathlib import Path
from hashlib import sha256
from functools import reduce
import json

from flint import fmpz_poly
from modular import coefficients


def verify(statement, certificate, order=33, degree=10):
    if sha256(statement.read_bytes()).hexdigest() != "446273dab05bd3f0894a17d71dc89af101144e58b3685c59ebb4cb06dc019ace":
        raise ValueError("unexpected registered statement")
    p = [fmpz_poly(row[::-1]) for row in coefficients(statement)]
    q = [fmpz_poly(row) for row in json.loads(certificate.read_text())]
    assert len(p) == 25 and len(q) == order+1 and max(row.degree() for row in q) == degree
    for lead in (p[-1], q[-1]):
        shifted_lead = lead(fmpz_poly([1, 1]))
        assert shifted_lead[0] and (all(c >= 0 for c in shifted_lead) or all(c <= 0 for c in shifted_lead))
    for k in range(len(q) - len(p), -1, -1):
        # Subtract a multiple of S^k P, shifted by k in the polynomial coefficients.
        shift = fmpz_poly([k, 1])
        shifted = [row(shift) for row in p]
        g = q[-1].gcd(shifted[-1])
        a = shifted[-1] // g
        b = q[-1] // g
        q = [a*v for v in q]
        for j, v in enumerate(shifted):
            q[k+j] -= b*v
        assert not q.pop()
        content = reduce(lambda u,v: u.gcd(v), q)
        if content:
            q = [v//content for v in q]
    assert not any(q)
    print("Zero remainder over Q(n)[S]. Both leading coefficients have a fixed nonzero sign for n >= 1.")


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("statement", type=Path)
    parser.add_argument("certificate", type=Path)
    args = parser.parse_args()
    verify(args.statement, args.certificate)
