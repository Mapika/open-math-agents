"""Enumerate Zanoni's ordered power sums up to a supplied inclusive bound."""
from math import isqrt
from sys import argv


def membership(limit):
    if limit < 2:
        return 2 & ((1 << (limit + 1)) - 1)
    ceiling = (1 << (limit + 1)) - 1
    # Bit s at index j means s has a representation ending in exponent j.
    tail = [0] * limit.bit_length()
    # Sum zero is the empty precursor. One can precede every nonempty chain.
    start = 3
    for base in range(2, isqrt(limit) + 1):
        power = base * base
        j = 2
        powers = []
        while power <= limit:
            powers.append((j, power))
            j += 1
            power *= base
        prior = start
        for t in tail[j:]:
            prior |= t
        for exponent, power in reversed(powers):
            old = tail[exponent]
            reach = (prior << power) & ceiling
            tail[exponent] = old | reach
            prior |= old
    result = 2  # the singleton 1^2
    for t in tail:
        result |= t
    return result


if __name__ == "__main__":
    limit = int(argv[1]) if len(argv) > 1 else 10_000_000
    assert limit >= 1190
    hits = membership(limit)
    mask = (1 << (limit + 1)) - 2  # all positive indices
    gaps = mask & ~hits
    last_gap = gaps.bit_length() - 1
    print(f"bound={limit}, positive nonmembers={gaps.bit_count()}, last={last_gap}")
    assert last_gap == 1190
