"""Count A343419 by enumerating the projected comparison signs with python-sat.

Usage: python verify.py 23 24 25
The unprojected comparisons determine a total ordering of the n positions.
"""

from argparse import ArgumentParser
from itertools import combinations

from pysat.solvers import Solver


def count_profiles(n, solver):
    if n < 2:
        return 1
    triples = combinations(range(n), 3)
    edges = {pair: k for k, pair in enumerate(combinations(range(n), 2), 1)}
    clauses = []
    for i, j, k in triples:
        ij, jk, ik = edges[i, j], edges[j, k], edges[i, k]
        clauses.extend(([-ij, -jk, ik], [ij, jk, -ik]))

    signs = []
    for gap in range(1, n):
        for direction in (1, -1):
            variable = len(edges) + len(signs) + 1
            signs.append(variable)
            comparisons = [direction * edges[i, i + gap] for i in range(n - gap)]
            clauses.extend([-literal, variable] for literal in comparisons)
            clauses.append([-variable, *comparisons])

    clauses.append([edges[0, n - 1]])
    normalized = 0
    with Solver(name=solver, bootstrap_with=clauses) as sat:
        while sat.solve():
            model = set(sat.get_model())
            signature = [v if v in model else -v for v in signs]
            sat.add_clause([-v for v in signature])
            normalized += 1
    return 2 * normalized


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('size', nargs='+', type=int)
    parser.add_argument('--solver', default='cadical195')
    args = parser.parse_args()
    for size in args.size:
        if size < 0:
            parser.error('size must be nonnegative')
        print(size, count_profiles(size, args.solver), flush=True)
