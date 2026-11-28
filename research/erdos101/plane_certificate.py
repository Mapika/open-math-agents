"""Exact finite-field nonvanishing certificates for generic first-round closures."""
from collections import Counter
from itertools import combinations
from math import comb
from random import Random

P = 2**61 - 1


def cross(a, b):
    return tuple((a[(i + 1) % 3] * b[(i + 2) % 3] -
                  a[(i + 2) % 3] * b[(i + 1) % 3]) % P for i in range(3))


def normalize(a):
    leading = next(x for x in a if x)
    inv = pow(leading, -1, P)
    return tuple(x * inv % P for x in a)


def code(a):
    x, y, z = normalize(a)
    return (x * P + y) * P + z


def check(anchors):
    b = len(anchors)
    lines = {ij: cross(anchors[ij[0]], anchors[ij[1]])
             for ij in combinations(range(b), 2)}
    carriers = {code(line): ij for ij, line in lines.items()}
    assert len(carriers) == comb(b, 2)
    labels = [(anchor, {ij for ij in lines if i in ij})
              for i, anchor in enumerate(anchors)]
    for (ij, line), (kl, other) in combinations(lines.items(), 2):
        if set(ij).isdisjoint(kl):
            point = cross(line, other)
            assert point[2] != 0
            labels.append((point, {ij, kl}))
    assert len({code(point) for point, _ in labels}) == len(labels)
    off = set()
    on = Counter()
    for (a, joins_a), (b0, joins_b) in combinations(labels, 2):
        common = joins_a & joins_b
        line = code(cross(a, b0))
        if common:
            assert common == {carriers[line]}
            on[line] += 1
        else:
            assert line not in carriers and line not in off
            off.add(line)
    assert len(on) == comb(b, 2)
    assert set(on.values()) == {comb(2 + comb(b - 2, 2), 2)}
    assert len(off) + sum(on.values()) == comb(len(labels), 2)
    print(f"{b} anchors, {len(labels)} closure labels, {len(on)} joins, "
          f"{len(off)} double off-join lines, {comb(len(labels), 2)} pairs")


if __name__ == '__main__':
    rng = Random(101)
    anchors = [(rng.randrange(1, 10000), rng.randrange(1, 10000), 1)
               for _ in range(12)]
    print('anchors =', anchors, flush=True)
    check(anchors[:6])
    check(anchors)
