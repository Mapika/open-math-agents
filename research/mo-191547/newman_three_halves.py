"""Verify the two finite intervals in the proof of Newman's basis question."""

from math import isqrt


def floor_power(n):
    return isqrt(n**3)


def verify():
    low, high = 1600, 63600
    terms = []
    while floor_power(len(terms)) <= high:
        terms.append(floor_power(len(terms)))

    # Each marked entry has the two summands that marked it as witnesses.
    pairs = bytearray(high + 1)
    for x in terms:
        for y in terms:
            if x + y > high:
                break
            pairs[x + y] = 1

    missing_pairs = [n for n in range(low, high + 1) if not pairs[n]]
    missing_triples = [
        n for n in range(low)
        if not any(pairs[n - z] for z in terms if z <= n)
    ]
    if missing_pairs or missing_triples:
        raise ValueError((missing_pairs, missing_triples))
    print(f"All {high - low + 1} pair sums and all {low} triple sums verified.")


if __name__ == "__main__":
    verify()
