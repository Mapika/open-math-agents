"""Exact finite checks for the alternating radix construction (Python 3)."""
from collections import Counter
from itertools import product


def gap(b, order):
    return ((b + 1)**order + b - 1) // b


def order_of(b, k):
    order = 0
    while k % b == 0:
        order += 1
        k //= b
    return order


def block_count(b, n, extra, k):
    """Return the predicted count when the proof's finite conditions apply."""
    width = b**(n + extra)
    threshold = 1
    while (b + 1)**threshold <= b * width:
        threshold += 1
    if threshold > n or gap(b, threshold - 1) >= width or gap(b, threshold) < width:
        return None
    h = 1
    while b**h <= k + 1:
        h += 1
    if b**threshold <= k or gap(b, threshold - 1) + k * gap(b, h - 1) > width:
        return None
    # The small boundary block must fit inside the averaging window.
    digits = k
    prefix = 0
    weight = 1
    while digits:
        digits, digit = divmod(digits, b)
        prefix += digit * weight
        weight *= b + 1
    if prefix >= width:
        return None
    return 2 * gap(b, order_of(b, k)) * b**(n - threshold)


def product_histogram(b, n, extra):
    """Direct integer multiplication by each individual polynomial factor."""
    coeff = [1]
    weights = [v for j in range(n) for v in (b**j, (b+1)**j)]
    if extra:
        weights.append(b**n)
    for weight in weights:
        nxt = [0] * (len(coeff) + (b-1)*weight)
        for i, c in enumerate(coeff):
            for digit in range(b):
                nxt[i + digit * weight] += c
        coeff = nxt
    return Counter(c for c in coeff if c)


def window_histogram(b, n, extra):
    """Sweep consecutive integer endpoints of the coefficient intervals."""
    width = b**(n+extra)
    changes = Counter()
    for digits in product(range(b), repeat=n):
        center = 0
        for digit in digits:
            center = (b+1)*center + digit
        changes[center] += 1
        changes[center+width] -= 1
    cover = prev = 0
    counts = Counter()
    for endpoint in sorted(changes):
        if cover:
            counts[cover] += endpoint-prev
        cover += changes[endpoint]
        prev = endpoint
    assert cover == 0
    return counts


if __name__ == '__main__':
    comparisons = formulas = 0
    for b, upper in ((2, 14), (3, 9), (4, 7), (5, 6)):
        for n in range(upper + 1):
            for extra in (0, 1):
                hist = window_histogram(b, n, extra)
                assert sum(k*c for k, c in hist.items()) == b**(2*n+extra)
                if (b+1)**n < 20000:
                    assert product_histogram(b, n, extra) == hist
                    comparisons += 1
                for k in range(1, 33):
                    prediction = block_count(b, n, extra, k)
                    if prediction is not None:
                        assert prediction == hist[k], (b,n,extra,k,prediction,hist[k])
                        formulas += 1
    print(f'{comparisons} full coefficient histograms, {formulas} exact multiplicity counts')
