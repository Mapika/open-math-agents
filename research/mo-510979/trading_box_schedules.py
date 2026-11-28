"""Replay box-trading certificates. Run with Python 3 and no dependencies."""

from math import comb
from pathlib import Path


def verify(n, trades, excess=0):
    contents = list(range(n))
    visits = [{token} for token in contents]
    assert len(trades) == comb(n, 2) + excess, (n, len(trades))
    for step, trade in enumerate(trades, start=1):
        assert len(trade) == 2, (n, step, trade)
        i, j = (ord(label) - ord("A") for label in trade)
        assert 0 <= i < n and 0 <= j < n and i != j, (n, step, trade)
        contents[i], contents[j] = contents[j], contents[i]
        for box in (i, j):
            token = contents[box]
            if excess == 0:
                assert token not in visits[box], (n, step, box, token)
            visits[box].add(token)
    assert all(occupants == set(range(n)) for occupants in visits)
    print(f"{n} boxes, {len(trades)} trades, {sum(map(len, visits))} distinct incidences")


if __name__ == "__main__":
    path = Path(__file__).with_suffix(".cert")
    for certificate in path.read_text().strip().split("\n\n"):
        header, *rows = certificate.splitlines()
        size, *excess = map(int, header.split())
        verify(size, " ".join(rows).split(), *excess)
