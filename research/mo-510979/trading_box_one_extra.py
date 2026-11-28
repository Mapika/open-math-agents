"""Cover all boxes in one extra trade using optimal schedules at twin odd sizes."""

import argparse
from math import comb
from pathlib import Path

def local_schedule(order):
    for name in ("trading_box_sparse.cert", "trading_box_schedules.cert"):
        file = Path(__file__).with_name(name)
        for block in file.read_text().strip().split("\n\n"):
            header, *rows = block.splitlines()
            if int(header.split()[0]) != order:
                continue
            pairs = " ".join(rows).split()
            if len(pairs) == comb(order, 2):
                return [(ord(x) - 65, ord(y) - 65) for x, y in pairs]
    if order % 4 == 1:
        from trading_box_prime_family import construct as exact_schedule
        return exact_schedule(order)
    raise ValueError(f"No internal certificate supplied for order {order}.")


def f(a, j, m):
    return (j + (a if j % 2 == 0 else -a)) % m


def inverse(p):
    result = [0] * len(p)
    for x, y in enumerate(p):
        result[y] = x
    return result


def after_zero(cycle):
    result = []
    x = cycle[0]
    while x != 0:
        result.append(x)
        x = cycle[x]
    assert len(result) == len(cycle) - 1
    return result


def prefix(m):
    p = [(j - 1) % m for j in range(m)]
    p[0], p[1] = p[1], p[0]
    q = [(j + 1) % m for j in range(m)]
    qi = inverse(q)
    star = after_zero([qi[x] for x in p])
    walk = [0] + after_zero(qi) + [m]
    original = [(m, x) for x in star] + list(zip(walk, walk[1:]))
    occupants = p + [p[0]]
    occupants[0] = m
    dual = []
    for a, b in original:
        dual.append((occupants[a], occupants[b]))
        occupants[a], occupants[b] = occupants[b], occupants[a]
    assert occupants == list(range(m + 1))
    return dual


def units(m, k):
    def group(size, first, remainder):
        coset = [(first + j * (m // size)) % m for j in range(size)]
        return [coset] + [[a] for a in remainder if a not in coset]

    even = group(k + 2, 2, range(2, m, 2))
    odd = group(k, 3, range(3, m - 1, 2))
    assert len(odd) == len(even) + 1
    return [u for a, b in zip(odd, even) for u in (a, b)] + odd[-1:]


def construct(n, k=5, get_local_schedule=local_schedule):
    product = k * (k + 2)
    if k < 5 or k % 2 == 0 or n < 2 * product + 1 or n % (4 * product) != 2 * product + 1:
        raise ValueError("Choose odd k >= 5 and n = 2*k*(k+2)+1 modulo 4*k*(k+2).")
    m = n - 1
    word = prefix(m)
    word.append((0, 1))
    stages = units(m, k)
    # Anchor j tracks the token at j immediately after the trade (0,1).
    where = list(range(m))
    occupants = list(range(m))

    def trade(x, y):
        i, j = occupants[x], occupants[y]
        where[i], where[j] = y, x
        occupants[x], occupants[y] = j, i
        word.append((x, y))

    for index, stage in enumerate(stages):
        a = stage[0]
        for j in range(m):
            dest = f(a, j, m)
            if where[j] != dest:
                partner = occupants[dest]
                assert f(a, partner, m) == where[j]
                trade(where[j], dest)
        if len(stage) == 1:
            continue
        b = stages[index + 1][0]
        stride = m // len(stage)
        bridge = [0] * m
        for j in range(m):
            bridge[f(a, j, m)] = f(b, j, m)
        template = get_local_schedule(len(stage))
        for residue in range(0, stride, 2):
            sites = [residue + stride * k for k in range(len(stage))]
            moves = [(sites[i], sites[j]) for i, j in template]
            for x, y in moves:
                trade(x, y)
            for x, y in reversed(moves):
                trade(bridge[x], bridge[y])
    # The actor now following anchor 1 retains the one missing visit to box 2.
    assert where[1] != 2
    word.append((where[1], 2))
    return word


def verify(n, k=5):
    trades = construct(n, k)
    assert len(trades) == comb(n, 2) + 1
    occupants = list(range(n))
    seen = [1 << x for x in range(n)]
    for a, b in trades:
        assert 0 <= a < n and 0 <= b < n and a != b
        occupants[a], occupants[b] = occupants[b], occupants[a]
        seen[a] |= 1 << occupants[a]
        seen[b] |= 1 << occupants[b]
    assert all(s == (1 << n) - 1 for s in seen)
    print(f"{n} boxes, {len(trades)} trades, {n*n} distinct incidences")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--k", type=int, default=5)
    parser.add_argument("orders", type=int, nargs="*")
    args = parser.parse_args()
    product = args.k * (args.k + 2)
    for order in args.orders or [2 * product + 1, 6 * product + 1]:
        verify(order, args.k)
