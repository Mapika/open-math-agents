"""Exact checks for Harris's square-root-deficit finite theorem (Python 3)."""

from itertools import combinations, permutations
from math import comb, factorial, isqrt
from random import Random


def permutation_counts(board, n):
    counts = [0] * (n + 1)
    for image in permutations(range(n)):
        counts[sum((i, j) in board for i, j in enumerate(image))] += 1
    return counts[0], counts[1]


def check_switch(n, b, delta, excess, p0, p1):
    """Here p0 and p1 are counts; both probabilities have denominator n!."""
    assert n * (n - delta + 1) * p1 <= n * b * p0 + factorial(n) * excess
    assert excess <= b * delta and delta * excess <= b * b
    assert excess**2 <= b**3


def check_small(random):
    tested = 0
    for n in range(1, 7):
        cells = [(i, j) for i in range(n) for j in range(n)]
        for b in range(1, n + 1):
            if n <= 4:
                boards = combinations(cells, b)
            else:
                boards = [random.sample(cells, b) for _ in range(23)]
            for marks in boards:
                board = set(marks)
                rows = [sum((i, j) in board for j in range(n)) for i in range(n)]
                cols = [sum((i, j) in board for i in range(n)) for j in range(n)]
                delta = max(rows + cols)
                excess = sum(max(rows[i] + cols[j] - delta, 0) for i, j in board)
                check_switch(n, b, delta, excess, *permutation_counts(board, n))
                tested += 1
    return tested


def block_counts(n, blocks):
    """Inclusion-exclusion via the rook polynomial of disjoint rectangles."""
    coefficients = [1]
    for rows, cols in blocks:
        block = [comb(rows, k) * comb(cols, k) * factorial(k)
                 for k in range(min(rows, cols) + 1)]
        product = [0] * (len(coefficients) + len(block) - 1)
        for i, left in enumerate(coefficients):
            for j, right in enumerate(block):
                product[i + j] += left * right
        coefficients = product
    p0 = p1 = 0
    remaining = factorial(n)
    for k, coeff in enumerate(coefficients):
        signed = (-1)**k * coeff * remaining
        p0 += signed
        p1 -= k * signed
        if k < n:
            remaining //= n - k
    return p0, p1


def check_blocks(random):
    boards = near_full = equal_threshold = 0
    for n in [12, 16, 25, 49, 64, 79, 80, 81, 100, 255, 256, 289, 361, 400, 1000]:
        for _ in range(100):
            blocks = []
            b = 0
            for _ in range(1 + random.randrange(4)):
                x, y = random.randint(1, 14), random.randint(1, 14)
                if b + x * y <= n:
                    blocks.append((x, y))
                    b += x * y
            if not blocks:
                continue
            delta = max(max(block) for block in blocks)
            largest_g = min(n - b, n + 2 - b - delta)
            if largest_g < 0:
                continue
            p0, p1 = block_counts(n, blocks)
            excess = sum(x * y * max(x + y - delta, 0) for x, y in blocks)
            check_switch(n, b, delta, excess, p0, p1)
            if n >= 80:
                assert 4 * p0 > factorial(n) and p1 < 2 * p0
            if largest_g >= 1 and (largest_g - 1)**2 >= 9 * n:
                assert p1 < p0
                near_full += 1
                if isqrt(n)**2 == n:
                    equal_threshold += 1
            boards += 1
    return boards, near_full, equal_threshold


def check_square_examples():
    tested = 0
    for t in range(2, 14):
        for g in range(t + 2):
            n = t * t + t - 1 + g
            p0, p1 = block_counts(n, [(t, t)])
            assert p0 > 0
            assert p0 * t**2 == p1 * (t**2 - t + g)
            assert (p1 > p0) == (g < t)
            assert (p1 == p0) == (g == t)
            tested += 1
    return tested


if __name__ == "__main__":
    random = Random(260)
    print("Small board checks:", check_small(random))
    print("Disjoint-block boards, in deficit range, and allowing exact threshold:",
          check_blocks(random))
    print("Square-block obstruction ratios:", check_square_examples())
