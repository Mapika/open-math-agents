"""Independent finite certificate for the sliding median image, OEIS A229016."""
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
    for w in order_words(8):
        input_count += 1
        y = tuple(sorted(w[i:i+3])[1] for i in range(6))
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
            for i in range(7-k):
                numerator[degree + i] += coeff * (-1)**i * comb(6-k,i)
    return [group_counts[k] for k in range(1,7)], {d:c for d,c in numerator.items() if c}


if __name__ == '__main__':
    counts, numerator = certificate()
    print('output order types by number of levels:',counts)
    print('numerator:', dict(sorted(numerator.items())))
    assert numerator == {1:2, 2:91, 3:137, 4:-148, 5:-4, 6:9, 7:1}
    for n in range(1,8):
        a = sum(c*comb(n-i+6,6) for i,c in numerator.items() if i<=n)
        assert 180*a == 22*n**6 + 396*n**5 + 835*n**4 - 1290*n**3 + 583*n**2 - 366*n + 180
