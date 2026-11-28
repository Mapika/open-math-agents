"""Check the overlap formula by enumerating ideals of the source's recursive posets."""
from functools import lru_cache
from itertools import product
from math import comb


def snake(word):
    # Natural indexing in the dual: the maximum numbered 0 becomes the minimum.
    predecessors = [set(), {0}, {0}, {1, 2}]
    for k, letter in enumerate(word, 1):
        turns = letter == "L" if k == 1 else letter != word[k - 2]
        endpoint = 2 * k - 1 if turns else 2 * k
        predecessors.extend([{endpoint}, {2 * k + 1, 2 * k + 2}])
    for i, lower in enumerate(predecessors):
        for j in tuple(lower):
            lower.update(predecessors[j])
    return predecessors


def induced(poset, subset):
    ordered = sorted(subset)
    return [{j for j, node in enumerate(ordered) if node in poset[x]} for x in ordered]


def ordinal(*parts):
    poset = []
    for part in parts:
        offset = len(poset)
        poset.extend(set(range(offset)) | {offset + j for j in lower} for lower in part)
    return poset


def rectangle(columns):
    return [{j for j in range(2 * columns)
             if j != i and j // columns <= i // columns and j % columns <= i % columns}
            for i in range(2 * columns)]


def order_values(poset, max_t):
    size = len(poset)
    pred = [sum(1 << j for j in row) for row in poset]

    @lru_cache(None)
    def extensions(mask, last):
        if mask == (1 << size) - 1:
            return (1,)
        distribution = [0] * (size - mask.bit_count() + 1)
        for j, need in enumerate(pred):
            if (mask >> j) & 1 or need & ~mask:
                continue
            shift = int(j < last)
            for i, count in enumerate(extensions(mask | (1 << j), j)):
                distribution[i + shift] += count
        return tuple(distribution)

    h = extensions(0, -1)
    return [sum(count * comb(t + size - 1 - i, size)
                for i, count in enumerate(h) if count and t + size - 1 - i >= size)
            for t in range(max_t + 1)]


def check(word, p):
    # p is the 1-based doubleton rank at the changed junction.
    swapped = word[:p - 1] + "".join("R" if x == "L" else "L" for x in word[p - 1:])
    before, after = snake(word), snake(swapped)
    d = len(before)
    n = len(word) + 1
    first = order_values(before, d + 2)
    second = order_values(after, d + 2)
    predicted = [0] * (d + 2)
    splits = {r for r in range(2, n) if word[r - 2] == word[r - 1]}
    for l in range(1, p):
        for r in range(p + 1, n + 1):
            if not all(j in splits for j in range(l + 1, r)):
                continue
            prefix = induced(before, range(2 * l - 1))
            suffix = induced(before, range(2 * r + 1, d))
            term = ordinal(prefix, [set()], rectangle(r - l), [set()], suffix)
            assert len(term) == d
            predicted = [a + b for a, b in zip(predicted, order_values(term, d + 1))]
    assert all(first[x + 1] - second[x + 1] == value for x, value in enumerate(predicted)), (word, p)


if __name__ == "__main__":
    checks = 0
    for length in range(2, 8):
        for letters in product("LR", repeat=length):
            word = "".join(letters)
            for p in range(2, length + 1):
                if word[p - 2] == word[p - 1]:
                    check(word, p)
                    checks += 1
    print(f"All {checks} oriented swaps through word length seven satisfy the polynomial formula.")
