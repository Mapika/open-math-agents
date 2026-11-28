"""Exact diagonal and non-diagonal maxima in Harris's finite corner cases (Python 3)."""

from itertools import combinations, permutations
from math import comb, factorial


def partitions(total, maximum):
    if total == 0:
        yield ()
    for value in range(min(total, maximum), 0, -1):
        for rest in partitions(total - value, value):
            yield (value,) + rest


def boards(n, a):
    """Columns are row bitmasks. Reordering equal-degree rows can give duplicates."""
    for degrees in partitions(a, n):
        if len(degrees) > n:
            continue
        states = {(0,) * n}
        for row, degree in enumerate(degrees):
            choices = list(combinations(range(n), degree))
            updated = set()
            for columns in states:
                for marked in choices:
                    new = list(columns)
                    for j in marked:
                        new[j] |= 1 << row
                    updated.add(tuple(sorted(new)))
            states = updated
        yield from states


def rook_counts(columns):
    """R[k] counts k nonattacking rooks on marked cells."""
    matchings = {0: 1}
    for column in columns:
        next_matchings = matchings.copy()
        for used, number in matchings.items():
            available = column & ~used
            while available:
                bit = available & -available
                next_mask = used | bit
                next_matchings[next_mask] = next_matchings.get(next_mask, 0) + number
                available -= bit
        matchings = next_matchings
    result = [0] * (len(columns) + 1)
    for used, number in matchings.items():
        result[used.bit_count()] += number
    return result


def tail(n, r, rook):
    if r == 0:
        return factorial(n)
    return sum((-1)**(k-r) * comb(k-1, r-1) * rook[k] * factorial(n-k)
               for k in range(r, n+1))


def direct_tail(n, r, columns):
    """Independent direct check on a maximizing representative."""
    return sum(sum((columns[j] >> i) & 1 for i, j in enumerate(image)) >= r
               for image in permutations(range(n)))


def is_diagonal(columns):
    rows = 0
    for column in columns:
        if column.bit_count() > 1 or rows & column:
            return False
        rows |= column
    return True


def evaluate():
    # Include N=2 starting at n=2; the original question assumes r>=2.
    parameter_pairs = {(r+2, r) for r in range(6)}
    parameter_pairs.update((r+N, r) for r, N in [(3, 3), (3, 4), (4, 3), (4, 4)])
    print("n r N a diagonal best_nondiagonal witness_columns_if_loss")
    for n in sorted({n for n, _ in parameter_pairs}):
        required = [r for k, r in sorted(parameter_pairs) if k == n]
        for a in range(min(required), n+1):
            thresholds = [r for r in required if r <= a]
            best = {r: (None, None) for r in thresholds}
            for columns in boards(n, a):
                if is_diagonal(columns):
                    continue
                rook = rook_counts(columns)
                for r in thresholds:
                    value = tail(n, r, rook)
                    if best[r][0] is None or value > best[r][0]:
                        best[r] = value, columns
            diagonal = tuple([0] * (n-a) + [1 << i for i in range(a)])
            for r in thresholds:
                diag_count = direct_tail(n, r, diagonal)
                assert diag_count == tail(n, r, rook_counts(diagonal))
                best_count, witness = best[r]
                if witness is not None:
                    assert direct_tail(n, r, witness) == best_count
                if r >= 3:
                    assert diag_count > best_count
                detail = witness if best_count is not None and best_count > diag_count else ""
                print(n, r, n-r, a, diag_count, best_count, detail)


if __name__ == "__main__":
    evaluate()
