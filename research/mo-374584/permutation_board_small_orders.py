"""Finite residual-board checks for the Harris small-order theorem, Python 3."""

from collections import Counter
from math import factorial


def partitions(total, cap):
    """Nonincreasing lists of positive integers with prescribed sum and cap."""
    if total == 0:
        yield ()
    for degree in range(min(cap, total), 0, -1):
        for tail in partitions(total - degree, degree):
            yield (degree,) + tail


def allocations(groups, needed):
    """How many columns to mark in each class having identical histories."""
    if not groups:
        if needed == 0:
            yield ()
        return
    _, size = groups[0]
    for count in range(min(size, needed) + 1):
        for tail in allocations(groups[1:], needed - count):
            yield (count,) + tail


def matrices(n, row_degrees, delta):
    """Columns are multisets of bit masks of their marked rows."""
    states = {(0,) * n}
    for row, degree in enumerate(row_degrees):
        updated = set()
        for columns in states:
            groups = tuple(Counter(columns).items())
            for counts in allocations(groups, degree):
                if any(k and mask.bit_count() >= delta
                       for (mask, _), k in zip(groups, counts)):
                    continue
                new = []
                for (mask, size), k in zip(groups, counts):
                    new.extend([mask] * (size - k))
                    new.extend([mask | (1 << row)] * k)
                updated.add(tuple(sorted(new)))
        states = updated
    for columns in states:
        if max(row_degrees[0], *(m.bit_count() for m in columns)) == delta:
            yield columns


def hit_counts(n, columns):
    """Compute the zero- and one-hit counts from all nonattacking rook sets."""
    matchings = {0: 1}
    for column in columns:
        following = matchings.copy()
        for used, number in matchings.items():
            available = column & ~used
            while available:
                bit = available & -available
                following[used | bit] = following.get(used | bit, 0) + number
                available -= bit
        matchings = following
    zero = one = 0
    for used, number in matchings.items():
        k = used.bit_count()
        term = (-1)**k * number * factorial(n - k)
        zero += term
        one -= k * term
    return zero, one


def needs_enumeration(n, b, delta):
    """Three inequalities necessary for the one-hit mass to double the zero-hit mass."""
    return (3 * b >= 2 * n
            and 2 * (n - 2 * delta + 1) <= b
            and (2 * n - b) * delta * (2 * (n - delta + 1) - b)
            <= 4 * min(b * delta**2, b**2))


def verify():
    rows = []
    for n in range(1, 80):
        tested = 0
        largest = None
        for b in range(1, n + 1):
            for delta in range(1, min(b, n + 2 - b) + 1):
                if not needs_enumeration(n, b, delta):
                    continue
                assert n <= 9, (n, b, delta)
                for degrees in partitions(b, delta):
                    for columns in matrices(n, degrees, delta):
                        zero, one = hit_counts(n, columns)
                        assert 0 <= zero <= factorial(n) and 0 <= one <= factorial(n)
                        if n in (3, 4):
                            assert one <= 4 * zero
                        if n >= 5:
                            assert one <= 2 * zero
                        if n >= 8:
                            assert one < 2 * zero
                        excess = one - 2 * zero
                        largest = excess if largest is None else max(largest, excess)
                        tested += 1
        if tested:
            rows.append((n, tested, largest))
    expected = [(1, 1, 1), (2, 3, 2), (3, 7, 2), (4, 24, 8),
                (5, 69, 0), (6, 184, 0), (7, 178, 0),
                (8, 850, -2400), (9, 4167, -25920)]
    assert rows == expected
    # One example per order attaining the claimed ratio or zero denominator.
    examples = {
        1: ((1,), (0, 1)),
        2: ((1, 1), (0, 2)),
        3: ((0, 1, 3), (1, 4)),
        4: ((0, 0, 3, 3), (4, 16)),
        5: ((0, 0, 0, 3, 3), (36, 72)),
        6: ((0, 0, 1, 1, 1, 1), (240, 480)),
        7: ((0, 0, 0, 0, 3, 3, 3), (1440, 2880)),
    }
    for n, (columns, expected_counts) in examples.items():
        assert hit_counts(n, columns) == expected_counts
    print("N   tested   largest N!(p1-2p0)")
    for n, tested, largest in rows:
        print(f"{n:1d} {tested:8d} {largest:17d}")


if __name__ == "__main__":
    verify()
