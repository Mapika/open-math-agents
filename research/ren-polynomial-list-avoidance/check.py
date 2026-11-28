"""Independent finite checks for the moment theorem and two degree lower bounds."""

from itertools import product
from math import comb, prod
from random import Random


def evaluate(coefficients, x, p):
    value = 0
    for coefficient in reversed(coefficients):
        value = (value * x + coefficient) % p
    return value


def monic_sums(p, k):
    """Directly evaluate the coefficient of each degree in the Euler product."""
    results = []
    for degree in range(k + 1):
        total = 0
        for lower in product(range(p), repeat=degree):
            coefficients = lower + (1,)
            value = prod(evaluate(coefficients, x, p) for x in range(1, p))
            total += pow(value, k, p)
        results.append(total % p)
    return results


def predicted_sums(p, k):
    coefficients = [1]
    for a in range(1, k + 1):
        eigenvalue = (-1) ** (k - a) * comb(k, a)
        new = coefficients + [0]
        for index, coefficient in enumerate(coefficients):
            new[index + 1] -= eigenvalue * coefficient
        coefficients = [c % p for c in new]
    return coefficients


def moment_image_size(p, k, lists):
    """Construct the complete set of reachable moment vectors."""
    image = {(0,) * k}
    for x, choices in enumerate(lists, start=1):
        vectors = [tuple(y * pow(x, j, p) % p for j in range(k)) for y in choices]
        image = {
            tuple((u + v) % p for u, v in zip(old, new))
            for old in image
            for new in vectors
        }
    return len(image)


def verify_lower_bound(p, d, forbidden):
    assert len(forbidden) == p
    assert all(len(set(row)) == d and all(0 <= v < p for v in row) for row in forbidden)
    count = 0
    for coefficients in product(range(p), repeat=d):
        assert any(evaluate(coefficients, x, p) in row for x, row in enumerate(forbidden))
        count += 1
    return count


if __name__ == "__main__":
    cases = [(p, k) for p in (2, 3, 5, 7) for k in range(1, p)]
    cases += [(p, k) for p in (11, 13, 17, 19) for k in range(1, 4)]
    for p, k in cases:
        observed = monic_sums(p, k)
        assert observed == predicted_sums(p, k), (p, k, observed)
        assert sum(observed[:-1]) % p != 0
    print(f"{len(cases)} complete monic-sum coefficient comparisons passed")

    rng = Random(498708)
    checked = 0
    for p, k in ((3, 2), (5, 2), (5, 3), (7, 2), (7, 3), (7, 4), (11, 2)):
        for _ in range(5):
            lists = [rng.sample(range(p), k + 1) for _ in range(1, p)]
            assert moment_image_size(p, k, lists) == p**k
            checked += 1
    print(f"{checked} exhaustive moment-image checks on fixed list families passed")

    cubic = [[0, 1, 3], [0, 1, 5], [0, 2, 4], [2, 3, 4], [1, 2, 6], [0, 1, 2], [0, 1, 2]]
    quartic = [
        [0, 1, 3, 4], [0, 1, 3, 4], [0, 1, 2, 3], [0, 1, 3, 5],
        [0, 2, 3, 5], [2, 3, 4, 6], [0, 1, 2, 3],
    ]
    for degree, lists in ((3, cubic), (4, quartic)):
        count = verify_lower_bound(7, degree, lists)
        print(f"p=7, d={degree}: checked all {count} lower-degree polynomials")
