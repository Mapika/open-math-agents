"""Exact checks of the finite counts in sheehan_random_intervals.md."""

from fractions import Fraction
from functools import cache
from itertools import combinations, permutations
from math import comb, factorial, perm, prod


def verify(lengths):
    n = sum(lengths)
    neighbors = [0] * n
    odd_components = []
    offset = 0
    for length in lengths:
        vertices = list(range(offset, offset + length))
        if length % 2:
            odd_components.append(vertices)
        for i, vertex in enumerate(vertices):
            neighbors[vertex] = (1 << vertices[i - 1]) | (1 << vertices[(i + 1) % length])
        offset += length
    t = len(odd_components)
    sizes = [len(component) for component in odd_components]

    @cache
    def matched(mask):
        if mask == 0:
            return True
        bit = mask & -mask
        choices = neighbors[bit.bit_length() - 1] & (mask ^ bit)
        while choices:
            partner = choices & -choices
            if matched(mask ^ bit ^ partner):
                return True
            choices ^= partner
        return False

    all_vertices = (1 << n) - 1
    for mask in range(1 << n):
        if mask.bit_count() == n - t:
            omitted = mask ^ all_vertices
            assert matched(mask) == all(
                sum((omitted >> v) & 1 for v in cycle) == 1 for cycle in odd_components
            )

    four_matches = good_blocks = simple_orders = simple_four = 0
    paired = [0] * (t + 1)
    orders = factorial(n - 1)
    for suffix in permutations(range(1, n)):
        order = (0,) + suffix
        wrapped = order * 2
        simple = all(not (neighbors[v] >> order[i - 1]) & 1 for i, v in enumerate(order))
        four_count = 0
        good = []
        for i in range(n):
            a, b, c, d = wrapped[i:i + 4]
            crossing = (neighbors[a] >> c) & (neighbors[b] >> d) & 1
            four_count += crossing
            if simple:
                assert matched((1 << a) | (1 << b) | (1 << c) | (1 << d)) == bool(crossing)
            if t:
                block = sum(1 << v for v in wrapped[i:i + t])
                good.append(matched(all_vertices ^ block))
        four_matches += four_count
        simple_orders += simple
        simple_four += simple and four_count > 0
        if t:
            good_blocks += sum(good)
            for d in range(1, t + 1):
                paired[d] += sum(good[i] and good[(i + d) % n] for i in range(n))
    assert Fraction(four_matches, orders * n) == Fraction(4 * n * (n - 3), perm(n, 4))
    if t:
        p = Fraction(factorial(t) * prod(sizes), perm(n, t))
        assert Fraction(good_blocks, orders * n) == p
        for d in range(1, t + 1):
            symmetric = sum(prod(s - 1 for s in subset) for subset in combinations(sizes, d))
            joint = p * Fraction(factorial(d) * symmetric, comb(t, d) * perm(n - t, d))
            assert Fraction(paired[d], orders * n) == joint
    print(f"{lengths}: {orders} cyclic orders, {simple_orders} simple, {simple_four} simple with crossing four-block")


if __name__ == "__main__":
    for partition in ((6,), (3, 3), (3, 4), (3, 5), (3, 6), (3, 3, 3)):
        verify(partition)
