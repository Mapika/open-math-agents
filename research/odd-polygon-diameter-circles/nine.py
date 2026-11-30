"""Exclude six distinct endpoints at order 9 times any power of 5.

Place the published small_powers.py and support_bound.py alongside this file.
Run with Python 3.9 or later, python-flint and assertions enabled.
"""
from itertools import combinations, permutations, product

from small_powers import possible, test
from support_bound import residual


def normalize(labels):
    translated = [(x - labels[0]) % 9 for x in labels]
    pivot = next(x for x in translated if x % 3)
    multiplier = pow(pivot, -1, 9)
    return tuple(x * multiplier % 9 for x in translated)


def representatives(polynomial):
    actions = [
        tuple(2 * i + (j ^ bit) for i, bit in zip(order, flips) for j in (0, 1))
        for order in permutations(range(3))
        for flips in product(range(2), repeat=3)
    ]
    assert all(polynomial[tuple(v[i] for i in perm)] == c
               for perm in actions for v, c in polynomial.items())

    remaining = {normalize((0,) + v) for v in product(range(9), repeat=5)
                 if any(x % 3 for x in v)}
    assert len(remaining) == (9**5 - 3**5) // 6 == 9801
    choices = []
    for labels in sorted(remaining):
        if labels in remaining:
            orbit = {normalize(tuple(labels[i] for i in perm)) for perm in actions}
            assert orbit <= remaining
            remaining.difference_update(orbit)
            choices.append(labels)
    assert not remaining and len(choices) == 320
    return choices


def excluded(polynomial, labels):
    bins = [[] for _ in range(9)]
    for v, c in polynomial.items():
        index = sum(a * b for a, b in zip(v, labels)) % 9
        bins[index].append((v[1:], c))

    equations = []
    for r in range(3):
        lanes = bins[r::3]
        pivot = min(range(3), key=lambda j: len(lanes[j]))
        for j in range(3):
            if j != pivot and (lanes[j] or lanes[pivot]):
                equations.append(lanes[j] + [(v, -c) for v, c in lanes[pivot]])

    comparisons = [
        tuple(int(k == i) - int(k == j) for k in range(1, 6))
        for i, j in combinations(range(6), 2) if labels[i] == labels[j]
    ]
    return not test(5, equations, comparisons)


def main():
    polynomial = residual()
    assert len(polynomial) == 657
    assert all(sum(v) == 0 for v in polynomial)
    choices = representatives(polynomial)
    for labels in choices:
        assert excluded(polynomial, labels), ("unresolved", labels)
        possible.cache_clear()
    print("fixed nine: 9801 normalized primitive vectors; 320 symmetry classes; all excluded")


if __name__ == "__main__":
    main()
