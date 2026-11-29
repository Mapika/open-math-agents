"""Verify closed translation intervals for seven-point pair-product orders."""
import lzma
import struct
from itertools import combinations_with_replacement
from pathlib import Path

START, END = 145, 290
TOTAL = 107498  # Conder, Marshall and Slinko, section 4.5
PAIRS = tuple(combinations_with_replacement(range(7), 2))
ROW = struct.Struct("<6H")


def check_group(data, seen):
    top = START
    order = None
    for tail in ROW.iter_unpack(data):
        values = (top,) + tail
        if not (top < END and tail[-1] > 0 and
                all(a > b for a, b in zip(values, tail))):
            raise ValueError("invalid tuple")
        products = [values[i] * values[j] for i, j in PAIRS]
        sums = [values[i] + values[j] for i, j in PAIRS]
        if order is None:
            order = tuple(sorted(range(len(PAIRS)), key=products.__getitem__))
            if order in seen:
                raise ValueError("duplicate order")
            seen.add(order)
        length = END - top
        for a, b in zip(order, order[1:]):
            gap = products[b] - products[a]
            if gap <= 0:
                raise ValueError("wrong order or tied products")
            drop = sums[a] - sums[b]
            if drop > 0:
                length = min(length, (gap - 1) // drop)
        if length <= 0:
            raise ValueError("translation makes no progress")
        top += length
    if top != END:
        raise ValueError("incomplete interval coverage")


def least_top(bottom):
    n = bottom
    for _ in range(6):
        n = n*n // bottom + 1
    return n


def main():
    seen = set()
    rows = 0
    with lzma.open(Path(__file__).with_name("translation-witnesses.xz"), "rb") as source:
        for _ in range(TOTAL):
            length = int.from_bytes(source.read(1), "little")
            if length == 0:
                raise ValueError("empty or absent group")
            data = source.read(ROW.size * length)
            if len(data) != ROW.size * length:
                raise ValueError("incomplete group")
            check_group(data, seen)
            rows += length
        if source.read(1):
            raise ValueError("unexpected data")
    if min(map(least_top, range(1, START + 1))) != START:
        raise ValueError("incorrect least top")
    print(f"{len(seen)} strict orders, {rows} closed intervals, [{START},{END}], minimum {START}")


if __name__ == "__main__":
    main()
