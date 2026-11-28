"""Check the finite optimizer theorem by direct permutation enumeration."""
from collections import Counter
from itertools import combinations, permutations
from math import factorial


def histories(n):
    return [sum(1 << (n * row + col) for row, col in enumerate(p))
            for p in permutations(range(n))]


def tails(board, paths, marks):
    frequencies = Counter((board & path).bit_count() for path in paths)
    counts = [0] * (marks + 2)
    for hits in reversed(range(marks + 1)):
        counts[hits] = counts[hits + 1] + frequencies[hits]
    return counts


def verify():
    checked = 0
    for n in range(2, 6):
        paths = histories(n)
        for a in range(2, n + 1):
            diagonal = sum(1 << ((n + 1) * i) for i in range(a))
            reference = tails(diagonal, paths, a)
            for cells in combinations(range(n * n), a):
                board = sum(1 << c for c in cells)
                actual = tails(board, paths, a)
                for r in range(2, a + 1):
                    if r * (a - r) <= (r - 1) * (n - r):
                        assert actual[r] <= reference[r], (n, a, r, cells)
                        checked += 1
    for n in range(2, 10):
        paths = histories(n)
        diagonal = sum(1 << ((n + 1) * i) for i in range(n))
        shifted = diagonal ^ (1 << (n*n - 1)) ^ (1 << (n*n - n - 1))
        assert len(paths) == factorial(n)
        assert tails(shifted, paths, n)[2] - tails(diagonal, paths, n)[2] == (-1)**(n+1)
    return checked


if __name__ == "__main__":
    print(f"Verified {verify():,} finite comparisons and the signed one-permutation gap at n=2,...,9.")
