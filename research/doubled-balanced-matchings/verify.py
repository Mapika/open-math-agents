"""Exact certificate for the labelled bipartite matching count, using Python 3."""
from collections import Counter
from itertools import combinations_with_replacement

n = 12
shifts = (0, 1, 4)
edges = (1 << (3*n)) - 1

def matchings(row, columns, mask):
    if row == n:
        yield mask
        return
    for j, shift in enumerate(shifts):
        column = 1 << ((row + shift) % n)
        if not columns & column:
            yield from matchings(row+1, columns | column,
                                 mask | (1 << (3*row+j)))

matches = list(matchings(0, 0, 0))
assert len(matches) == len(set(matches)) == 113
counts = Counter()
for a, b, c in combinations_with_replacement(sorted(matches), 3):
    if a & b & c:
        continue
    twice = (a & b) | (a & c) | (b & c)
    once = a ^ b ^ c
    counts[once, twice] += 3 if a == b or b == c else 6

total = sum(v * counts.get((once, edges ^ once ^ twice), 0)
            for (once, twice), v in counts.items())
assert total == 14117040
assert total == 90 * 156856
k = 299
assert 90 * 156856**k * 3**30 < 3**(11*k+1)
print(f"{len(matches)} perfect matchings; {total} ordered six-covers; n={11*k+1}")
