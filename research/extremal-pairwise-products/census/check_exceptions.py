"""Verify all ten exceptional real orderings and their least attainable top."""
from itertools import combinations_with_replacement
from math import isqrt
from pathlib import Path

PAIRS = tuple(combinations_with_replacement(range(8), 2))


def realize_below(cap, marks):
    """Search all strictly decreasing tuples whose entries are in [1, cap]."""
    comparisons = []
    # These nested pairs are the only comparisons not forced by monotonicity.
    for j in range(1, 8):
        for i in range(j):
            for p in range(i+1, j):
                for q in range(p, j):
                    if marks[p]+marks[q] < marks[i]+marks[j]:
                        comparisons.append((i, j, p, q))
                    else:
                        comparisons.append((p, q, i, j))

    def search(lo, hi):
        while True:
            prev = lo[:], hi[:]
            for i in range(1, 8):
                hi[i] = min(hi[i], hi[i-1]-1)
                lo[7-i] = max(lo[7-i], lo[8-i]+1)
            if any(a > b for a, b in zip(lo, hi)):
                return False
            for a, b, c, d in comparisons:  # x_a*x_b < x_c*x_d
                lower = lo[a]*lo[b]
                upper = hi[c]*hi[d]-1
                if lower > upper:
                    return False
                if a == b:
                    hi[a] = min(hi[a], isqrt(upper))
                else:
                    hi[a] = min(hi[a], upper//lo[b])
                    hi[b] = min(hi[b], upper//lo[a])
                if c == d:
                    lo[c] = max(lo[c], isqrt(lower)+1)
                else:
                    lo[c] = max(lo[c], lower//hi[d]+1)
                    lo[d] = max(lo[d], lower//hi[c]+1)
            if prev == (lo, hi):
                break
        choices = [i for i in range(8) if lo[i] < hi[i]]
        if not choices:
            return True
        i = min(choices, key=lambda j: hi[j]-lo[j])
        for v in range(lo[i], hi[i]+1):
            left, right = lo[:], hi[:]
            left[i] = right[i] = v
            if search(left, right):
                return True
        return False

    for bottom in range(1, cap-6):
        if search([bottom]*8, [cap]*7+[bottom]):
            return True
    return False


def main():
    distinct = set()
    file = Path(__file__).with_name("exceptional-orders.txt")
    for line in file.read_text().splitlines():
        least, negatives, positive = (list(map(int, field.split())) for field in line.split("|"))
        cap, = least
        assert len(negatives) == len(positive) == 8
        assert all(a < b for a, b in zip(negatives, negatives[1:]))
        assert all(a > b for a, b in zip(positive, positive[1:]))
        assert positive[-1] > 0 and positive[0] == cap and cap > 307
        scores = [-negatives[i]-negatives[j] for i, j in PAIRS]
        products = [positive[i]*positive[j] for i, j in PAIRS]
        order = tuple(sorted(range(36), key=scores.__getitem__))
        assert len(set(scores)) == len(set(products)) == 36
        assert order == tuple(sorted(range(36), key=products.__getitem__))
        assert order not in distinct
        distinct.add(order)
        assert not realize_below(cap-1, negatives)
        print(cap, *positive)
    assert len(distinct) == 10


if __name__ == "__main__":
    main()
