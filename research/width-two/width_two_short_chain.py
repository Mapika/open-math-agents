"""Exact nonnegativity certificates for width-two order polynomials with shorter chain ≤5.

Run with Python 3. No external packages are required. Monomials are tuples of
variable indices in sorted order, with an index repeated according to its exponent.
"""
from collections import Counter
from itertools import combinations, combinations_with_replacement
from math import comb, factorial


def endpoint_words(size):
    for opening_positions in combinations(range(2 * size), size):
        word = [1 if j in opening_positions else -1 for j in range(2 * size)]
        if all(sum(word[:j]) >= 0 for j in range(1, len(word) + 1)):
            yield word


def row_types(word):
    closed = opened = 0
    intervals = []
    for step in word:
        if step == 1:
            opened += 1
        else:
            closed += 1
        if closed < opened:
            intervals.append(range(closed + 1, opened + 1))
    return intervals


def multiply_by_linear(polynomial, variables, constant):
    result = Counter()
    for monomial, coefficient in polynomial.items():
        if coefficient:
            result[monomial] += constant * coefficient
            for variable in variables:
                result[tuple(sorted((*monomial, variable)))] += coefficient
    return result


def scaled_linear_term(size, intervals):
    # Variable zero counts all rows with no marked cells.
    variables = range(len(intervals) + 1)
    result = Counter()
    for k in range(size + 1):
        columns = list(combinations(range(1, size + 1), k))
        coefficient = Counter()
        for groups in combinations_with_replacement(range(1, len(variables)), k):
            choices = sum(all(j in intervals[g - 1] for g, j in zip(groups, selection))
                          for selection in columns)
            if not choices:
                continue
            # k! times a product of binomial polynomials in the group sizes.
            multiplicities = Counter(groups)
            factor = factorial(k)
            for count in multiplicities.values():
                factor //= factorial(count)
            term = {(): choices * factor}
            for group, count in multiplicities.items():
                for offset in range(count):
                    term = multiply_by_linear(term, [group], -offset)
            coefficient.update(term)
        for offset in range(size - k):
            coefficient = multiply_by_linear(coefficient, variables, offset)
        sign = (-1) ** k
        result.update({m: sign * c for m, c in coefficient.items()})
    return result


def nonnegative_certificate(polynomial):
    # Double the input, permitting a unit square term to remove 2 at its midpoint.
    remainder = {m: 2 * c for m, c in polynomial.items() if c}
    # Compare exponent vectors in descending variable order, as in colex order.
    def exponent_order(monomial):
        return sum(16 ** index for index in monomial)
    witness = []
    for middle in sorted(remainder, key=exponent_order):
        if remainder[middle] >= 0:
            continue
        candidates = []
        for low, high in combinations(sorted(set(middle)), 2):
            common = list(middle)
            common.remove(low)
            common.remove(high)
            left = tuple(sorted((*common, low, low)))
            right = tuple(sorted((*common, high, high)))
            capacity = min(remainder.get(left, 0), remainder.get(right, 0))
            if capacity > 0:
                candidates.append((capacity, exponent_order(right), exponent_order(left),
                                   tuple(common), low, high, left, right))
        for _, _, _, common, low, high, left, right in sorted(candidates, reverse=True):
            weight = min(-remainder[middle] // 2, remainder[left], remainder[right])
            if weight:
                remainder[middle] += 2 * weight
                remainder[left] -= weight
                remainder[right] -= weight
                witness.append((common, low, high, weight))
            if remainder[middle] == 0:
                break
        if remainder[middle] < 0:
            raise ArithmeticError(f"could not certify monomial {middle}")
    if any(c < 0 for c in remainder.values()):
        raise ArithmeticError("negative remainder")

    # Independently expand the returned monomial multiples of (x_low - x_high)^2.
    recovered = Counter(remainder)
    for common, low, high, weight in witness:
        for pair, scale in [((low, low), 1), ((low, high), -2), ((high, high), 1)]:
            recovered[tuple(sorted((*common, *pair)))] += scale * weight
    if any(recovered[m] != 2 * polynomial[m] for m in set(recovered) | set(polynomial)):
        raise ArithmeticError("certificate identity failed")
    return len(witness)


if __name__ == "__main__":
    for size in range(1, 6):
        words = squares = 0
        for word in endpoint_words(size):
            squares += nonnegative_certificate(scaled_linear_term(size, row_types(word)))
            words += 1
        print(f"short chain {size}: {words} words, {squares} monomial-weighted squares")
