"""Exact source-poset checks of the Jacobi expansion and both strict inequalities."""
from fractions import Fraction
from functools import cache
from itertools import product
from math import comb, factorial

from generalized_snake_swap import order_values, snake


def raise_weight(k):
    return Fraction(k + 3, 2*k + 3)


def lower_weight(k):
    return Fraction(k, 2*k + 3)


def weighted_rows(*pairs):
    result = {}
    for weight, row in pairs:
        for k, coefficient in row.items():
            result[k] = result.get(k, 0) + weight*coefficient
    return {k: x for k, x in result.items() if x}


def raised(row):
    return {k + 1: raise_weight(k)*x for k, x in row.items()}


def times_v(row):
    lowered = {k - 1: lower_weight(k)*x for k, x in row.items() if k}
    return weighted_rows((1, raised(row)), (1, lowered))


@cache
def jacobi_product(k, t):
    if min(k, t) < 0:
        return {}
    if t == 0:
        return {k: Fraction(1)}
    return weighted_rows((1/raise_weight(t - 1), times_v(jacobi_product(k, t - 1))),
                         (-lower_weight(t - 1)/raise_weight(t - 1), jacobi_product(k, t - 2)))


def difference(k, t):
    return weighted_rows((1, jacobi_product(k, t)), (-1, raised(jacobi_product(k, t - 1))))


def beta(a, b, c):
    if b == 0:
        return Fraction(0)
    s, size, t = a+b, a+b+c, b+c
    return (Fraction(s+2, 2*s+3) * Fraction(2*size+3, 2*size+4)
            * Fraction(2*b, 2*b+1) * Fraction(t+2, t))


def check_kernels(max_index):
    frequencies = 0
    for k in range(max_index + 1):
        for t in range(1, max_index + 1):
            row = jacobi_product(k, t)
            first = difference(k, t)
            mixed = weighted_rows((1, first), (-lower_weight(k), difference(k-1, t-1)))
            assert set(first) <= set(row)
            if t >= 2:
                assert set(mixed) <= set(row)
            for j, coefficient in row.items():
                c = (k+t-j)//2
                a, b = k-c, t-c
                loss = beta(a, b, c)
                assert first.get(j, 0) == coefficient*(1-loss) >= 0
                if t >= 2:
                    cross = loss*beta(a, c, b-1) if b and c else 0
                    ratio = 1-loss-beta(a, c, b)+cross
                    assert mixed.get(j, 0) == coefficient*ratio >= 0
                frequencies += 1
    return frequencies


@cache
def basis(n, j):
    # h(z) transformed back from normalized Jacobi degree j at degree n.
    narayana = [comb(j+1, i)*comb(j+1, i+1)//(j+1) for i in range(j+1)]
    return [sum((-1)**r * comb(n-j, r) * narayana[i-r]
                for r in range(n-j+1) if 0 <= i-r <= j) for i in range(n+1)]


def taylor_coefficient(poly, degree):
    return sum(comb(i, degree)*poly[i] for i in range(degree, len(poly)))


def jacobi_coordinates(h, n):
    result = {}
    remainder = h[:]
    for j in range(n, -1, -1):
        item = basis(n, j)
        weight = Fraction(taylor_coefficient(remainder, n-j), taylor_coefficient(item, n-j))
        if weight:
            assert (n-j) % 2 == 0
            result[j] = weight
            remainder = [x-weight*y for x, y in zip(remainder, item)]
    assert not any(remainder)
    return result


def ordinary_coefficients(values):
    # Return d! times monomial coefficients, via exact forward differences.
    d = len(values)-1
    coefficients = [0]*(d+1)
    falling = [1]
    for k in range(d+1):
        weight = values[0] * (factorial(d)//factorial(k))
        for i, x in enumerate(falling):
            coefficients[i] += weight*x
        falling = [x-k*y for x,y in zip([0]+falling, falling+[0])]
        values = [b-a for a,b in zip(values, values[1:])]
    return coefficients


def check_words(max_length):
    previous = {}
    word_count = swap_count = coefficient_count = 0
    for length in range(max_length+1):
        rows = {}
        ehrhart = {}
        for letters in product('LR', repeat=length):
            word = ''.join(letters)
            n, d = length+1, 2*length+4
            weak = order_values(snake(word), d+1)
            h = [sum((-1)**j*comb(d+1, j)*weak[i+1-j] for j in range(i+1)) for i in range(n+1)]
            row = jacobi_coordinates(h, n)
            assert all(x > 0 for x in row.values())
            if length:
                remainder = weighted_rows((1, row), (-1, raised(previous[word[:-1]])))
                assert all(x > 0 for x in remainder.values())
            rows[word] = row
            omega = ordinary_coefficients(weak[:-1])
            assert omega[0] == 0 and min(omega[1:]) > 0
            ehrhart[word] = ordinary_coefficients(weak[1:])
            word_count += 1
            coefficient_count += d
        for word, before in ehrhart.items():
            for p in range(1, length):
                if word[p-1] != word[p]:
                    continue
                swapped = word[:p] + ''.join('R' if x == 'L' else 'L' for x in word[p:])
                gain = [x-y for x, y in zip(before, ehrhart[swapped])]
                assert gain[0] == 0 and min(gain[1:]) > 0
                swap_count += 1
                coefficient_count += len(gain)-1
        previous = rows
    return word_count, swap_count, coefficient_count


if __name__ == '__main__':
    frequencies = check_kernels(32)
    words, swaps, coefficients = check_words(8)
    print(f'{frequencies} Jacobi-product frequencies, {words} source words, '
          f'{swaps} oriented swaps, {coefficients} strictly positive coefficients verified.')
