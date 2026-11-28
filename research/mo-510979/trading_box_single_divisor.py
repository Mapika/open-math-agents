"""Cover all boxes in one extra trade using one proper odd divisor."""

import argparse
from math import comb

from trading_box_one_extra import f, prefix


# Positions 0,1,...,p-1 form one forbidden cycle, and p,...,2p-1 the other.
LOCAL = {
    3: "FC DA BA EC DC DA FB EB BA FC ED FE",
    5: "IB IG IE IJ IA IF ID CH HJ JE EB BA AG GF FI HF HG HE HD HB AD DF FJ JE EH CF BC AC BD CG FG CJ BG AJ AB AD DE EJ CD CG",
    7: "LJ LG LC LM LE LA LH LD LN LB LF IE EK KD DH HM MC CN NF FB BG GA AL CJ CA CI CF CG CD CE CB KF FM ME EG GJ JB BA AN NC GH GB GK GA GJ MJ JI IK KF FN NG KH KM KD KB KJ ED DI IJ JA AM MK MB MN FA AI IE EH HD DM HN EN HJ BH DH DN BD HI FI AF EF EN BI IJ",
}


def cycles(permutation, sites):
    result = []
    remaining = set(sites)
    while remaining:
        x = min(remaining)
        cycle = []
        while x in remaining:
            remaining.remove(x)
            cycle.append(x)
            x = permutation[x]
        assert x == cycle[0]
        result.append(cycle)
    return result


def local_word(p):
    return [(ord(a) - 65, ord(b) - 65) for a, b in LOCAL[p].split()]


def verify_local(p, word):
    n = 2 * p
    assert len(word) == n * (n - 2) // 2
    at = list(range(n))
    visits = [{i} for i in range(n)]
    for x, y in word:
        at[x], at[y] = at[y], at[x]
        assert x not in visits[at[x]] and y not in visits[at[y]]
        visits[at[x]].add(x)
        visits[at[y]].add(y)
    for i, visited in enumerate(visits):
        forbidden = p * (i // p) + (i + 1) % p
        assert visited == set(range(n)) - {forbidden}


def construct(n, p=3, template=None):
    m = n - 1
    h = m // 2
    if n % 4 != 3 or p < 3 or p % 2 == 0 or h % p or h <= p:
        raise ValueError("Choose odd n=3 modulo 4 and an odd proper divisor p of (n-1)/2.")
    if template is None:
        template = local_word(p)
    verify_local(p, template)
    stride = m // p
    even_reserved = {(2 + stride*j) % m for j in range(p)}
    odd_reserved = {(1 + stride*j) % m for j in range(p)}
    odd = [x for x in range(3, m - 1, 2) if x not in odd_reserved]
    even = [x for x in range(2, m, 2) if x not in even_reserved]
    assert len(even) == len(odd)
    b = 1 + stride
    displacements = [0] + [x for z in zip(odd, even) for x in z] + [b]
    word = prefix(m) + [(0, 1)]
    for a, d in zip(displacements, displacements[1:]):
        for j in range(m):
            x, y = f(a, j, m), f(d, j, m)
            if x < y:
                word.append((x, y))

    bridge = [0] * m
    missing = [0] * m
    for j in range(m):
        x = f(b, j, m)
        bridge[x] = f(2, j, m)
        missing[x] = f(1, j, m)
    pos = f(b, 1, m)
    for base in range(0, stride, 2):
        first = list(range(base, m, stride))
        second = [bridge[x] for x in first]
        parts = cycles(missing, first + second)
        assert sorted(map(len, parts)) == [p, p]
        sites = parts[0] + parts[1]
        for a, d in template:
            x, y = sites[a], sites[d]
            if pos == x:
                pos = y
            elif pos == y:
                pos = x
            word.append((x, y))
    assert pos != 2
    word.append((pos, 2))
    return word


def verify(n, p):
    trades = construct(n, p)
    assert len(trades) == comb(n, 2) + 1
    at = list(range(n))
    visits = [1 << i for i in range(n)]
    for a, b in trades:
        assert 0 <= a < n and 0 <= b < n and a != b
        at[a], at[b] = at[b], at[a]
        visits[at[a]] |= 1 << a
        visits[at[b]] |= 1 << b
    assert all(v == (1 << n) - 1 for v in visits)
    print(f"{n} boxes, divisor {p}, {len(trades)} trades, full coverage")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--p", type=int, default=3)
    parser.add_argument("orders", type=int, nargs="*")
    args = parser.parse_args()
    for n in args.orders or [2 * args.p * h + 1 for h in (3, 5, 7, 9, 11)]:
        verify(n, args.p)
