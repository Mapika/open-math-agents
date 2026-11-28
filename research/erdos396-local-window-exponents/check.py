"""Exact comparisons for the fixed-prime window formula, using only the standard library."""

from functools import cache
from itertools import combinations
from math import sqrt


def valuation(n, p):
    assert n > 0
    result = 0
    while n % p == 0:
        n //= p
        result += 1
    return result


def factorial_valuation(n, p):
    result = 0
    while n:
        n //= p
        result += n
    return result


def central_valuation(n, p):
    return factorial_valuation(2 * n, p) - 2 * factorial_valuation(n, p)


def fail(n, shifts, p):
    return central_valuation(n, p) < sum(valuation(abs(n - i), p) for i in shifts)


@cache
def words_below(p, length, incoming, threshold, unit=False):
    """Count words with a specified carry into the bottom digit and <threshold carries."""
    if threshold <= 0:
        return 0
    if length == 0:
        return int(not unit)
    if threshold > length:
        return (p - 1) * p ** (length - 1) if unit else p**length
    no_carry = (p - 1 - incoming) // 2 + 1
    carry = p - no_carry
    return (
        (no_carry - int(unit)) * words_below(p, length - 1, 0, threshold)
        + carry * words_below(p, length - 1, 1, threshold - 1)
    )


def shift_constants(p, shifts):
    return {
        i: sum(valuation(abs(i - j), p) for j in shifts if i != j) - central_valuation(i, p)
        for i in shifts
    }


def exact(p, shifts, depth):
    cutoff = 1
    while p**cutoff <= 2 * max(shifts):
        cutoff += 1
    if depth < cutoff:
        return sum(fail(n, shifts, p) for n in range(max(shifts) + 1, p**depth))
    modulus = p**cutoff
    result = 0
    for i, b in shift_constants(p, shifts).items():
        for a in range(cutoff, depth):
            result += words_below(p, depth - a, 0, a + b, unit=True)
    for r in range(modulus):
        if r in shifts:
            continue
        demand = sum(valuation(abs(r - i), p) for i in shifts)
        result += words_below(p, depth - cutoff, 2 * r // modulus, demand - central_valuation(r, p))
        if r <= max(shifts) and fail(r, shifts, p):
            result -= 1
    return result


def unit_counts(p, t):
    """Coefficients through t of P(z)/((1-z)Q(z))."""
    linear, quadratic = (1, 1) if p == 2 else ((p - 1) // 2, p)
    numerator = (0, 1) if p == 2 else (linear, p - 1)
    exact_weight = [0] * (max(t, 2) + 1)
    exact_weight[1], exact_weight[2] = numerator
    for k in range(2, t + 1):
        exact_weight[k] += linear * exact_weight[k - 1] + quadratic * exact_weight[k - 2]
    return sum(exact_weight[:t + 1]) if t >= 0 else 0


def leading(p, shifts, depth):
    a, b = (1, 1) if p == 2 else ((p - 1) // 2, p)
    lam = (a + sqrt(a * a + 4 * b)) / 2
    r = 1 / lam
    num = r * r if p == 2 else a * r + (p - 1) * r * r
    k = num / (r * (1 - r) * (a + 2 * b * r))
    return k * lam**depth * sum(lam ** (c - 1) for c in shift_constants(p, shifts).values())


def main():
    tested = endpoints = 0
    for p, maximum in [(2, 12), (3, 8), (5, 6), (7, 5), (11, 4)]:
        for depth in range(1, maximum + 1):
            nmax = p**depth
            for size in range(1, 6):
                for shifts in combinations(range(5), size):
                    count = sum(fail(n, shifts, p) for n in range(max(shifts) + 1, nmax))
                    assert exact(p, shifts, depth) == count, (p, shifts, depth)
                    if shifts == (0,):
                        assert count == unit_counts(p, depth - 1)
                    tested += 1
                    endpoints += max(0, nmax - max(shifts) - 1)
    print(f"{tested} exact counts, {endpoints:,} endpoint comparisons")
    for p in (2, 3, 5, 7):
        shifts = tuple(range(18))
        for depth in (40, 80, 160):
            count = exact(p, shifts, depth)
            print(f"p={p:2} D={depth:3} width=18 ratio={count / leading(p, shifts, depth):.12f}")


if __name__ == "__main__":
    main()
