"""Finite portion of the decimal-prefix starting-value classification."""

from collections import Counter


def legal(total, used):
    """All positive unused terms with x a decimal prefix of total + x."""
    moves = set()
    denominator = 9
    while denominator <= total:
        quotient, remainder = divmod(total, denominator)
        moves.add(quotient)
        if remainder == 0:
            moves.add(quotient - 1)
        denominator = 10 * denominator + 9
    return moves - used - {0}


def branch(start):
    # At these three starts the largest-term rule supplies a short certificate.
    choose = max if start in {60, 68, 70} else min
    used = {start}
    total = start
    while total < 9 * (max(used) + 1):
        moves = legal(total, used)
        if not moves:
            return None
        term = choose(moves)
        assert str(total + term).startswith(str(term))
        used.add(term)
        total += term
    return len(used)


def dead_levels(starts):
    paths = [(v,) for v in starts]
    while paths:
        yield len(paths), max(map(sum, paths))
        paths = [p + (v,) for p in paths for v in legal(sum(p), set(p))]


if __name__ == "__main__":
    finite = (*range(60, 64), *range(66, 99))
    counts = Counter(branch(v) for v in finite)
    assert None not in counts
    print("Finite viable seeds and terms until certified:", sorted(counts.items()))
    assert list(dead_levels(range(1, 60))) == [
        (59, 59), (56, 65), (23, 72), (5, 80), (1, 80)
    ]
    assert list(dead_levels([64, 65])) == [(2, 65), (2, 72), (1, 80)]
