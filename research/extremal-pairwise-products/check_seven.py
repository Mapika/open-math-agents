"""Verify Schoenfield's seven-point case using the published exact chamber count."""
from itertools import combinations_with_replacement
from pathlib import Path
import lzma

def extremal(bottom):
    x = bottom
    for _ in range(6):
        x = x * x // bottom + 1
    return x

def main():
    maximum = 145
    assert min(extremal(b) for b in range(1, maximum + 1)) == maximum
    raw = lzma.decompress(Path(__file__).with_name("seven-witnesses.xz").read_bytes())
    assert len(raw) == 6 * 107498
    seen = set()
    pairs = list(combinations_with_replacement(range(7), 2))
    for start in range(0, len(raw), 6):
        x = (maximum, *raw[start:start+6])
        assert all(a > b > 0 for a, b in zip(x, x[1:]))
        products = [x[i]*x[j] for i, j in pairs]
        assert len(set(products)) == 28
        order = bytes(sorted(range(28), key=products.__getitem__))
        assert order not in seen
        seen.add(order)
    assert len(seen) == 107498
    print("Verified 107498 distinct strict product orderings, each with largest integer 145.")

if __name__ == "__main__":
    main()
