"""Exact checks of the mixed ordinal-sum theorem and its rational basis test."""
from fractions import Fraction
from itertools import combinations, product
from math import comb, factorial



def snake_interior(word):
    # Braun-Jal's two matched chains and one cross cover at every letter.
    rows = [set(), set()]
    for rank, letter in enumerate(word):
        for side in range(2):
            previous = 2*rank + side
            lower = rows[previous] | {previous}
            if side == int(letter == 'L'):
                other = 2*rank + 1-side
                lower |= rows[other] | {other}
            rows.append(lower)
    return rows


def ordinal(*parts):
    rows = []
    for part in parts:
        base = len(rows)
        earlier = set(range(base))
        rows.extend(earlier | {base + j for j in lower} for lower in part)
    return rows


def ordinary_coefficients(values):
    # Coefficients multiplied by d!, reconstructed by Newton differences.
    d = len(values)-1
    result = [0]*(d+1)
    falling = [1]
    for k in range(d+1):
        scalar = values[0]*(factorial(d)//factorial(k))
        for i, c in enumerate(falling):
            result[i] += scalar*c
        falling = [x-k*y for x, y in zip([0]+falling, falling+[0])]
        values = [y-x for x, y in zip(values, values[1:])]
    return result


def h_pair(a, b):
    return [comb(a, i) * comb(b, i) for i in range(min(a, b) + 1)]


def basis_weights(h, a, b):
    f = list(h) + [0] * (min(a, b) + 1 - len(h))
    weights = []
    for k in range(min(a, b) + 1):
        pair = h_pair(a - k, b - k)
        weight = Fraction(sum(f), sum(pair))
        weights.append(weight)
        cumulative = 0
        divided = []
        for x, y in zip(f, pair, strict=True):
            cumulative += x - weight*y
            divided.append(cumulative)
        assert divided.pop() == 0
        f = divided
    assert sum(weights) == 1
    return weights


def ideals(poset):
    result = {0}
    for i, lower in enumerate(poset):
        need = sum(1 << j for j in lower)
        assert all(j < i for j in lower)
        result.update([mask | (1 << i) for mask in result if need & ~mask == 0])
    return sorted(result)


def order_counts(poset):
    # Direct count by the ideals occupied by the first t labels.
    n = len(poset)
    masks = ideals(poset)
    predecessors = [[i for i, a in enumerate(masks) if a & ~b == 0] for b in masks]
    counts = [int(mask == 0) for mask in masks]
    values = [counts[-1]]
    for _ in range(n + 1):
        counts = [sum(counts[i] for i in lower) for lower in predecessors]
        values.append(counts[-1])
    h = [sum((-1)**j * comb(n+1, j) * values[i+1-j]
             for j in range(i+1)) for i in range(n+1)]
    while h[-1] == 0:
        h.pop()
    return values[:-1], h


def chain_pair(a, b):
    return [set(range(i)) for i in range(a)] + [set(range(a, a+i)) for i in range(b)]


def check(poset, a, b, connected):
    assert len(poset) == a + b
    values, h = order_counts(poset)
    weights = basis_weights(h, a, b)
    assert min(weights) >= 0
    coefficients = ordinary_coefficients(values)
    assert coefficients[0] == 0
    assert all(x > 0 for x in coefficients[2:])
    assert (coefficients[1] > 0) == connected
    assert coefficients[1] >= 0


def check_mixed():
    count = 0
    for length in range(5):
        for letters in product('LR', repeat=length):
            word = ''.join(letters)
            interior = snake_interior(word)
            n = length + 1
            for bottom, top in product(range(2), repeat=2):
                strip = ordinal([set()]*bottom, interior, [set()]*top)
                a, b = n+bottom+top, n
                check(strip, a, b, bool(n >= 2 or bottom or top))
                count += 1
                for p, q in [(1, 0), (2, 1), (3, 2), (0, 2)]:
                    pair = chain_pair(p, q)
                    for blocks in [(strip, pair), (pair, strip), (strip, pair, strip)]:
                        copies = len(blocks)-1
                        check(ordinal(*blocks), copies*a+p, copies*b+q, True)
                        count += 1
    return count


def check_negative_weight():
    poset = chain_pair(3, 2)
    poset[4].add(0)
    values, h = order_counts(poset)
    assert h == [1, 5, 3]
    assert basis_weights(h, 3, 2) == [Fraction(9, 10), Fraction(-1, 15), Fraction(1, 6)]
    assert all(x > 0 for x in ordinary_coefficients(values)[1:])


def check_small_distributive_lattices(max_generators):
    # Extend each naturally labelled poset by adding a last element above an ideal.
    generation = [[]]
    count = 0
    for size in range(max_generators + 1):
        following = []
        for poset in generation:
            masks = ideals(poset)
            if size < max_generators:
                following.extend(poset + [{i for i in range(size) if mask >> i & 1}]
                                 for mask in masks)
            def incomparable(a, b):
                return (a & b) not in (a, b)
            if any(incomparable(a, b) and incomparable(a, c) and incomparable(b, c)
                   for a, b, c in combinations(masks, 3)):
                continue
            rows = [{i for i, x in enumerate(masks) if x != mask and x & ~mask == 0}
                    for mask in masks]
            # Each doubleton contributes one element to each chain, singletons to the first.
            ranks = {x.bit_count() for x in masks}
            b = len(masks) - len(ranks)
            check(rows, len(masks)-b, b, True)
            count += 1
        generation = following
    return count


if __name__ == '__main__':
    check_negative_weight()
    print(f'{check_mixed()} exact mixed and single-strip sign and support checks')
    print(f'{check_small_distributive_lattices(5)} width-two-or-less ideal lattices checked')
