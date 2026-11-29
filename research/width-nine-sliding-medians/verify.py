"""Independent finite certificate for the sliding median image, OEIS A229017."""
from collections import Counter, defaultdict
from math import comb


def order_words(length):
    if length == 1:
        yield (0,)
        return
    for prefix in order_words(length - 1):
        k = 1 + max(prefix)
        for v in range(k):
            if v != prefix[-1]:
                yield prefix + (v,)
        for v in range(k + 1):
            yield tuple(x + (x >= v) for x in prefix) + (v,)


def certificate():
    profiles = defaultdict(set)
    input_count = 0
    for w in order_words(9):
        input_count += 1
        y = tuple(sorted(w[i:i+3])[1] for i in range(7))
        levels = sorted(set(y))
        pattern = tuple(levels.index(v) for v in y)
        endpoints = [-1] + levels + [max(w) + 1]
        minimum = tuple(b-a-1 for a, b in zip(endpoints, endpoints[1:]))
        profiles[pattern].add(minimum)
    print('input and output order types:', input_count, len(profiles))
    numerator = Counter()
    group_counts = Counter()
    for pattern, alternatives in profiles.items():
        k = 1 + max(pattern)
        group_counts[k] += 1
        minimal = []
        for g in sorted(alternatives, key=sum):
            if not any(all(x <= y for x,y in zip(s,g)) for s in minimal):
                minimal.append(g)
        terms = Counter()
        for g in minimal:
            updates = Counter({g: 1})
            for s, coeff in terms.items():
                joint = tuple(map(max, zip(s,g)))
                updates[joint] -= coeff
            terms.update(updates)
            terms = Counter({s: c for s,c in terms.items() if c})
        for g, coeff in terms.items():
            degree = k - 1 + sum(g)
            for i in range(8-k):
                numerator[degree + i] += coeff * (-1)**i * comb(7-k,i)
    return [group_counts[k] for k in range(1,8)], {d:c for d,c in numerator.items() if c}


if __name__ == '__main__':
    counts, numerator = certificate()
    print('output order types by number of levels:',counts)
    print('numerator:', dict(sorted(numerator.items())))
    assert numerator == {1: 2, 2: 177, 3: 566, 4: -405, 5: -268, 6: 121, 7: 8, 8: -1}
    for n in range(1, 9):
        a = sum(c * comb(n - i + 7, 7) for i, c in numerator.items() if i <= n)
        assert (1260 * a == 50*n**7 + 1631*n**6 + 7511*n**5 - 5950*n**4
                - 3115*n**3 + 4319*n**2 - 3186*n + 1260)
