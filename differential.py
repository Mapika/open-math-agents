"""Verify the fifth-order generating-function target for A110128."""
from argparse import ArgumentParser
import json
from hashlib import sha256
from pathlib import Path

from flint import fmpz_poly, nmod_mat

from review_operator import verify as verify_multiple


def ordinary_equation(rows, initial):
    """Return coefficient polynomials for the ordinary derivatives and the forcing term."""
    t = fmpz_poly([0, 1])
    order = len(rows)-1
    degree = max(poly.degree() for poly in rows)
    operators = [fmpz_poly([]) for _ in range(degree+1)]
    for j, poly in enumerate(rows):
        # Horner in theta-j on the derivative basis t^k D^k.
        weights = [0]*(degree+1)
        for coeff in reversed(poly.coeffs()):
            weights = [coeff-j*weights[0]] + [
                weights[k-1]+(k-j)*weights[k] for k in range(1,degree+1)]
        for k, weight in enumerate(weights):
            operators[k] += weight*t**(order-j+k)
    forcing = fmpz_poly([
        sum(poly(n)*initial[n+j] for j, poly in enumerate(rows) if n+j >= 0)
        for n in range(-order, 1)])
    return operators, forcing


def check(statement, table, write_ode=None):
    source = Path(__file__).with_name("operator82.json")
    rows = [fmpz_poly(row) for row in json.loads(source.read_text())]
    assert len(rows) == 83 and max(p.degree() for p in rows) == 5
    assert rows[-1] == fmpz_poly([-576])
    assert max(abs(int(c)).bit_length() for p in rows for c in p) == 59
    verify_multiple(statement,source,order=82,degree=5)

    assert sha256(table.read_bytes()).hexdigest() == "1ab61b146a54543bbb665708c7c618e24179bf8f4bf861280d69dbd638884956"
    values = dict(tuple(map(int,line.split())) for line in table.read_text().splitlines() if line.strip())
    prime = 1000000007
    fits = []
    for n in range(1,499):
        powers = [pow(n,k,prime) for k in range(6)]
        fits.append([values[n+j]%prime*v%prime for j in range(83) for v in powers])
        assert sum(poly(n)*values[n+j] for j,poly in enumerate(rows)) == 0
    assert nmod_mat(fits,prime).rank() == 497

    ops, forcing = ordinary_equation(rows,values)
    for i in range(601):
        # Coefficient in t^i D^k A: each monomial t^v yields (i-v+k)_k a(i-v+k).
        value = 0
        for k,poly in enumerate(ops):
            for v,c in enumerate(poly):
                if not c or v > i:
                    continue
                m = i-v+k
                factor = 1
                for l in range(k):
                    factor *= m-l
                value += c*factor*values[m]
        assert value == forcing[i]
    if write_ode:
        write_ode.write_text(json.dumps({
            "derivative_rows_ascending": [[int(c) for c in p] for p in ops],
            "right_hand_side_ascending": [int(c) for c in forcing]},
            separators=(",",":"))+"\n")
    print("498-column rational kernel has dimension one. Verified the full fifth-order equation through degree 600.")


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("statement",type=Path)
    parser.add_argument("benchmark",type=Path)
    parser.add_argument("--write-ode",type=Path)
    args = parser.parse_args()
    check(args.statement,args.benchmark,args.write_ode)
