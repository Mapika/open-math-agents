"""Exact enumeration of regular radius-three orientations near two consecutive vertices."""
from collections import Counter
from itertools import product

LENGTH = 11
steps = (-3, -2, -1, 1, 2, 3)
signs = list(product((0, 1), repeat=3))
by_weight = {i: [sign for sign in signs if sum(sign) == i] for i in range(4)}
counts = Counter()
suffixes = set()

def neighbors(word, i):
    return {i + d for d in steps
            if (word[i][d-1] if d > 0 else 1 - word[i+d][-d-1])}

def extend(word):
    i = len(word)
    if i >= 9:
        counts[i] += 1
    if i == LENGTH:
        suffixes.add(tuple(word[3:9]))
        return
    incoming_from_left = sum(word[i-d][d-1] for d in (1, 2, 3))
    for sign in by_weight[incoming_from_left]:
        word.append(sign)
        if i >= 9:
            first = neighbors(word, i-3)
            new = set().union(*(neighbors(word, j) for j in first)) - first
            if len(new) != 3:
                word.pop()
                continue
        extend(word)
        word.pop()

for prefix in product(signs, repeat=3):
    extend(list(prefix))
assert suffixes == {((0,0,0),)*6, ((1,1,1),)*6}
print(sorted(counts.items()))
print('Every admissible eleven-symbol window has one orientation at positions 3 through 8.')
