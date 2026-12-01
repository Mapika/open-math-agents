"""Reproduce the exact A110128 certificate and transfer it to Kauers's original recurrence.

Run in ordinary Python mode with SymPy, NumPy and python-flint installed.
Arguments are the registered Lean statement and the OEIS a110128_1.txt operator.
"""
import argparse
import ast
from hashlib import sha256
import json
from pathlib import Path

from flint import fmpz_mpoly_ctx, fmpz_poly

from bulk import eliminate
from connection import connection, parity, q, s, verify as verify_connection
from differential import ordinary_equation
from edges import evaluate
from exact import enumerate_counts
from modular import coefficients
from review_operator import verify as verify_multiple


def compare_original(path, rows):
    assert sha256(path.read_bytes()).hexdigest() == "d07d3c7576d3749b31a56250408400f094ef5dfe7e5192558a42d436656074dc"
    ctx = fmpz_mpoly_ctx.get(("n","Sn"))
    n, shift = ctx.gens()

    def polynomial(node):
        if isinstance(node, ast.Name):
            return {"n":n,"Sn":shift}[node.id]
        if isinstance(node, ast.Constant) and type(node.value) is int:
            return ctx.constant(node.value)
        if isinstance(node, ast.UnaryOp) and isinstance(node.op, (ast.UAdd,ast.USub)):
            v = polynomial(node.operand)
            return v if isinstance(node.op,ast.UAdd) else -v
        if isinstance(node, ast.BinOp):
            left = polynomial(node.left)
            if isinstance(node.op, ast.Pow) and isinstance(node.right, ast.Constant):
                k = node.right.value
                assert type(k) is int and 0 <= k <= 64
                return left**k
            right = polynomial(node.right)
            if isinstance(node.op,ast.Add):
                return left + right
            if isinstance(node.op,ast.Sub):
                return left - right
            if isinstance(node.op,ast.Mult):
                return left * right
        raise ValueError(f"unrecognized polynomial syntax: {type(node).__name__}")

    source = ast.parse(path.read_text().strip().replace("^","**"), mode="eval")
    expected = ctx.from_dict({(k,j):int(c) for j,row in enumerate(rows)
                              for k,c in enumerate(row) if c})
    assert polynomial(source.body) == expected


def run(statement, original):
    op_file = Path(__file__).with_name("operator82.json")
    op = json.loads(op_file.read_text())
    registered = [fmpz_poly(r[::-1]) for r in coefficients(statement)]
    compare_original(original,registered)
    print("All 25 registered polynomial coefficients match Kauers's source.",flush=True)
    verify_multiple(statement,op_file,order=82,degree=5)

    # All starts 1..58 use only the directly enumerated positive counts through 82.
    initial = enumerate_counts(82,1)
    for n in range(1,59):
        assert sum(p(n)*initial[n+j] for j,p in enumerate(registered)) == 0
    aux = list(map(fmpz_poly,op))
    assert aux[-1] == fmpz_poly([-576])
    _,forcing = ordinary_equation(aux,initial)
    verify_connection([connection(q),connection(s)],[parity(0),parity(1)])
    _,boundaries = eliminate(op)
    actual = evaluate(boundaries)
    assert actual == forcing and actual.degree() == 80
    print("The projected residual equals the degree-80 initial polynomial exactly.")
    print("The order-82 residual vanishes for every positive index. All 58 startup windows pass.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("run in normal Python mode to enable arithmetic checks")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("statement",type=Path)
    parser.add_argument("original",type=Path)
    args = parser.parse_args()
    run(args.statement,args.original)
