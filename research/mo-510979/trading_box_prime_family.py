"""Construct and replay optimal box trades at orders 1 modulo 4."""

import argparse
from collections import Counter
from math import comb
from pathlib import Path

# Left endpoints of the adjacent swaps removed from the five final rounds.
CUT = ((0, 2), (1, 3, -1), (0, 2, 4, -2),
       (1, 3, 5, -3, -1), (0, 2, 4, 6, -4, -2))
PATCH = ((0, 1), (0, -2), (2, 5), (2, 4), (1, 2), (1, 3), (0, 1),
         (0, -1), (0, 3), (2, 3), (3, 5), (3, 4), (4, 6), (4, 5),
         (6, 7), (-2, -1), (-3, -1), (1, -1), (1, 2), (2, -2), (-4, -3))
PATCH10 = PATCH[:14] + ((8, 9), (7, 9), (1, 9), (1, 2), (2, 8), (6, 7))


def arrivals(occupants, trades):
    result = Counter()
    for x, y in trades:
        occupants[x], occupants[y] = occupants[y], occupants[x]
        result[x, occupants[x]] += 1
        result[y, occupants[y]] += 1
    return result


def verify_local_identity():
    old = [(x, x + 1) for row in CUT for x in row]
    start = {x: x - 3 if x % 2 == 0 else x + 1 for x in range(-4, 8)}
    arrivals(start, reversed(old))
    old_arrivals = arrivals(start.copy(), old)
    new_arrivals = arrivals(start.copy(), PATCH)
    assert new_arrivals == old_arrivals + Counter({(1, 0): 1, (2, 0): 1})


def cycles(permutation):
    todo = set(range(len(permutation)))
    result = []
    while todo:
        x = min(todo)
        cycle = []
        while x in todo:
            todo.remove(x)
            cycle.append(x)
            x = permutation[x]
        result.append(cycle)
    return result


def coordinate_maps(g):
    m = len(g)
    orbits = cycles(g)
    f = list(range(m))
    if m % 4 == 2:
        orbit, = orbits
        for i, x in enumerate(orbit):
            f[x] = orbit[(1 - i) % m]
    else:
        assert sorted(map(len, orbits)) == [3, m - 3]
        for orbit in orbits:
            for a, b in zip(orbit[1::2], orbit[2::2]):
                f[a], f[b] = b, a
        a, b = (orbit[0] for orbit in orbits)
        f[a], f[b] = b, a
    gf = [g[f[x]] for x in range(m)]
    w = list(range(m))
    swaps = []
    for orbit in cycles(gf):
        if len(orbit) == 2:
            swaps.append(orbit)
        else:
            assert len(orbit) % 2 == 1
            for i, x in enumerate(orbit):
                w[x] = orbit[(i + (len(orbit) + 1) // 2) % len(orbit)]
    for (a, b), (c, d) in zip(swaps[::2], swaps[1::2]):
        w[a], w[c], w[b], w[d] = c, b, d, a
    assert all(w[w[x]] == gf[x] for x in range(m))
    c = [w[f[x]] for x in range(m)]
    assert all(c[f[c[x]]] == g[x] for x in range(m))
    return f, c


def round_trades(cycle, r):
    m = len(cycle)
    for x in range((1 + r) % 2, m, 2):
        yield cycle[x], cycle[(x + 1) % m]


def construct(n):
    if n < 1 or n % 4 != 1:
        raise ValueError("Choose a positive number of boxes congruent to 1 modulo 4.")
    if n == 1:
        return []
    if n < 21:
        small = {5: "AB AC AD DE CD BC AB BE CE DE",
                 9: "CA CB CI CF CD CH CE GI ID DE EB BH HA AF FC AG AD AI AB FH HD DG GB BI IA EG FG FH DH EH BG BE EI EF DI FG"}
        if n in small:
            pairs = small[n].split()
        else:
            certificates = Path(__file__).with_name("trading_box_schedules.cert")
            block = next(b for b in certificates.read_text().split("\n\n")
                         if b.splitlines()[:1] == [str(n)])
            pairs = block.split()[1:]
        return [tuple(ord(a) - ord("A") for a in pair) for pair in pairs]
    m = (n - 1) // 2
    cycle = list(range(m))
    b_trades = []
    for r in range(m - 4):
        cut_index = r - (m - 9)
        cut = {x % m for x in CUT[cut_index]} if cut_index >= 0 else set()
        b_trades.extend((x, y) for x, y in round_trades(cycle, r) if x not in cut)
    patch = PATCH10 if m == 10 else PATCH
    b_trades.extend((x % m, y % m) for x, y in patch)
    g = [(j + (3 if j % 2 == 0 else -1)) % m for j in range(m)]
    if m % 4 == 0:
        occupants = [0] * m
        for j, x in enumerate(g):
            occupants[x] = j
        for x, y in b_trades:
            occupants[x], occupants[y] = occupants[y], occupants[x]
        for x, j in enumerate(occupants):
            g[j] = x
        b_trades.reverse()
    f, c = coordinate_maps(g)
    cycle = [z for x in range(m) if x < f[x] for z in (x, f[x])]
    half = [e for r in range(m - 1) for e in round_trades(cycle, r)]
    half.extend((x, m + c[x]) for x in range(m))

    port = 2 * m
    half.extend((port, (1 + k) % m) for k in range(m))
    half.extend(((1 - k) % m, -k % m) for k in range(m - 1))

    half.extend((m + x, m + y) for x, y in b_trades)

    def twin(x):
        return (x + m) % (2 * m) if x < port else port

    return list(reversed(half)) + [(twin(x), twin(y)) for x, y in half]


def verify(n, trades):
    assert len(trades) == comb(n, 2)
    visited = [1 << x for x in range(n)]
    occupants = list(range(n))
    for x, y in trades:
        assert 0 <= x < n and 0 <= y < n and x != y
        occupants[x], occupants[y] = occupants[y], occupants[x]
        for box in (x, y):
            bit = 1 << occupants[box]
            assert not visited[box] & bit
            visited[box] |= bit
    assert all(mask == (1 << n) - 1 for mask in visited)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("orders", nargs="*", type=int, default=list(range(1, 254, 4)))
    args = parser.parse_args()
    verify_local_identity()
    for n in args.orders:
        schedule = construct(n)
        verify(n, schedule)
        print(f"{n} boxes, {len(schedule)} trades, {n*n} distinct incidences")
