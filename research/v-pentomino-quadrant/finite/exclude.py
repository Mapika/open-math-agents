"""Encode a possible violation of the proposed square-board upper bound."""
from itertools import combinations, product
from pathlib import Path
import sys


def cnf(side, pattern, path):
    budget = side**2 - 5 * ((side**2-12)//5 + 1)
    if side < 32 or not 8 <= budget < 12:
        raise ValueError("requires disjoint 16-square corners and an 8..11 hole budget")
    pairs = [{(0, 0), (2, 0)}, {(0, 3), (3, 2)}]
    by_cell = {(i, j): [] for i, j in product(range(side), repeat=2)}
    clauses = []
    variables = 0
    def new():
        nonlocal variables
        variables += 1
        return variables
    for i, j, a, b in product(range(side-2), range(side-2), (0, 2), (0, 2)):
        tile = new()
        covered = {(i+a, j+k) for k in range(3)} | {(i+k, j+b) for k in range(3)}
        for cell in covered:
            by_cell[cell].append(tile)
    corners = [[], [], [], []]
    others = []
    for (i, j), choices in by_cell.items():
        # The normalized 16-square has exactly the two fixed holes.
        if i < 16 and j < 16:
            if (i, j) in pairs[pattern]:
                clauses.extend([[-v] for v in choices])
                continue
        else:
            h = new()
            choices.append(h)
            if min(i,side-1-i)<16 and min(j,side-1-j)<16:
                corners[2*(i>=side-16)+(j>=side-16)].append(h)
            else:
                others.append(h)
        clauses.append(choices)
        clauses.extend([-x,-y] for x,y in combinations(choices,2))

    # Monotone unary counter. The jth output must be true if at least j+1
    # inputs are true. Conversely, setting flags to the actual thresholds works.
    def thresholds(inputs, limit):
        old = []
        for x in inputs:
            nxt = [new() for _ in range(min(len(old)+1, limit))]
            clauses.append([-x, nxt[0]])
            for j, var in enumerate(old):
                clauses.append([-var, nxt[j]])
                if j+1 < len(nxt):
                    clauses.append([-var, -x, nxt[j+1]])
            old = nxt
        return old

    spare = budget - 8
    for corner in corners[1:]:
        # Each other 16-square contains a 9-square with at least two holes.
        others.extend(thresholds(corner, 2+spare+1)[2:])
    total = thresholds(others, spare+1)
    if len(total)>spare:
        clauses.append([-total[spare]])
    with Path(path).open('w') as fp:
        print('p cnf', variables, len(clauses), file=fp)
        for c in clauses:
            print(*c, 0, file=fp)


if __name__ == '__main__':
    cnf(int(sys.argv[1]), int(sys.argv[2]), sys.argv[3])
