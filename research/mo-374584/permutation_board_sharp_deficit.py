"""Check the per-cell inequality and the integer cutoff in the two-hit proof."""

from collections import Counter
from itertools import combinations, permutations
from math import comb
from random import Random


def check_board(n, marks):
    marked = set(marks)
    degrees_r = Counter(i for i, j in marked)
    degrees_c = Counter(j for i, j in marked)
    b = len(marked)
    delta = max(max(degrees_r.values()), max(degrees_c.values()))
    q = max(n - 2 * delta + 1, n - b)
    zeros = 0
    unique = Counter()
    for permutation in permutations(range(n)):
        hits = [(i, j) for i, j in enumerate(permutation) if (i, j) in marked]
        if not hits:
            zeros += 1
        if len(hits) == 1:
            unique[hits[0]] += 1
    for i, j in marked:
        choices = n - degrees_r[i] - degrees_c[j] + 1
        assert choices * unique[i, j] <= zeros
        assert q * unique[i, j] <= zeros
    if q > 0:
        excess = sum(max(0, degrees_r[i] + degrees_c[j] - delta) for i, j in marked)
        assert q * (n - delta + 1) * sum(unique.values()) <= (b * q + excess) * zeros
    return len(unique)


def main():
    random = Random(374584)
    boards = marked_events = integer_cases = 0
    for n in range(1, 7):
        grid = [(i, j) for i in range(n) for j in range(n)]
        for b in range(1, n + 1):
            samples = (combinations(grid, b) if n <= 4
                       else (random.sample(grid, b) for _ in range(25)))
            for marks in samples:
                marked_events += check_board(n, marks)
                boards += 1

    for g in range(2, 36):
        for delta in range(g, g * g):
            # Largest possible b subject to b+delta <= n-g < g².
            for b in range(delta, g * g - delta):
                # Smallest ambient n gives the least possible Q for this triple.
                n = b + delta + g
                N = n - 2
                q = max(N - 2 * delta + 1, N - b)
                assert q > 0 and b * b // delta <= (g - 1) * q
                integer_cases += 1
    for t in range(2, 60):
        n = t * t + 2 * t
        remaining = n - 2 - t
        one = t * comb(remaining, t - 1)
        zero = comb(remaining, t)
        assert one * (t * t - 1) == zero * t * t and one > zero
    print(f"{boards} boards, {marked_events} occupied sole-hit cells, "
          f"{integer_cases} arithmetic cases, 58 square-block examples")


if __name__ == "__main__":
    main()
