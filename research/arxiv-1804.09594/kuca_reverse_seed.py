"""Finite symbolic contradiction for the exceptional reflected seed in Kuca's problem.

A triple (j,h,t) denotes jD + hn + t, where D=n*n-n+1. The checked
window ends before 4D+7n. For n>=17 the tuples used between consecutive
j levels are ordered lexicographically, and two distinct tuples in the
box 0<=h<=7, -6<=t<=1 cannot give the same index at fixed j.
"""
from itertools import product

ZERO = (0, 0, 0)
ONE = (0, 0, 1)
SHORT = (0, 1, 0)
LONG = (1, 1, 0)
STEPS = ((1, 0, 0), (1, 1, -1), LONG)
SEED = {ZERO, SHORT, (0, 2, -1)}


def add(x, y):
    return tuple(a + b for a, b in zip(x, y))


# All possible nonzero positions up to and including shell j=4. If the
# three earlier entries all vanish, the largest entry in an edge vanishes.
support = set(SEED)
for shell in range(1, 5):
    following = {add(x, d) for x in support if x[0] == shell - 1 for d in STEPS}
    support.update(x for x in following if x >= LONG)

patterns = [p for p in product((0, 1), repeat=4) if p[0] == (sum(p[1:]) == 1)]
known = dict.fromkeys(SEED, 1)

# Base of each recurrence edge, position being inferred (in order
# base, base+1, base+n, base+L), and its forced value.
schedule = [
    ((0, 0, 0), 3, 0), ((0, 1, 0), 3, 1), ((0, 2, -1), 3, 1),
    ((0, 2, -2), 3, 1), ((1, 1, 0), 3, 1), ((1, 2, -1), 0, 0),
    ((1, 2, -2), 3, 1), ((1, 1, -1), 3, 0), ((1, 2, 0), 3, 1),
    ((1, 3, -2), 3, 0), ((1, 3, -1), 3, 1), ((2, 2, -2), 3, 1),
    ((2, 3, -1), 0, 0), ((2, 3, -2), 3, 1), ((2, 2, -1), 3, 1),
]


def completions(base):
    positions = [add(base, d) for d in (ZERO, ONE, SHORT, LONG)]
    assert all(0 <= j <= 4 and 0 <= h <= 7 and -6 <= t <= 1 for j, h, t in positions)
    values = [known.get(x) if x in support else 0 for x in positions]
    return positions, [p for p in patterns if all(v is None or v == b for v, b in zip(values, p))]


for base, index, value in schedule:
    positions, options = completions(base)
    assert {p[index] for p in options} == {value}, (base, index, value, options)
    known[positions[index]] = value

# The base and two successors all equal 1, impossible for an exact-one output.
_, options = completions((3, 3, -2))
assert not options
print('The reflected seed {0, n, 2n-1} has no continuation through 4L-2 for n >= 17.')
