"""Check the single cross-relation formula from order-ideal chains, exactly."""

from fractions import Fraction
from math import comb, factorial


def order_values(m, n, relations):
    """Count chains of t ideals ending at the full ideal, for 0 <= t <= m+n."""
    valid = [[all(i >= r or j < s for r, s in relations)
              for j in range(n + 1)] for i in range(m + 1)]
    layer = [[0] * (n + 1) for _ in range(m + 1)]
    layer[0][0] = 1
    values = [0]
    for _ in range(m + n):
        cumulative = [[0] * (n + 1) for _ in range(m + 1)]
        for i in range(m + 1):
            row_sum = 0
            for j in range(n + 1):
                row_sum += layer[i][j]
                cumulative[i][j] = row_sum + (cumulative[i - 1][j] if i else 0)
        layer = [[cumulative[i][j] if valid[i][j] else 0
                  for j in range(n + 1)] for i in range(m + 1)]
        values.append(layer[m][n])
    return values


def interpolate_scaled(values):
    """Return all monomial coefficients multiplied by the degree factorial."""
    degree = len(values) - 1
    scale = factorial(degree)
    result = [0] * (degree + 1)
    falling = [1]
    for k in range(degree + 1):
        weight = values[0] * (scale // factorial(k))
        for j, value in enumerate(falling):
            result[j] += weight * value
        values = [y - x for x, y in zip(values, values[1:])]
        following = [0] * (len(falling) + 1)
        for j, value in enumerate(falling):
            following[j] -= k * value
            following[j + 1] += value
        falling = following
    return result


def main():
    cases = 0
    coefficients = 0
    for size in range(2, 19):
        for m in range(1, size):
            n = size - m
            for r in range(1, m + 1):
                for s in range(1, n + 1):
                    a, b, c, d = r - 1, m - r, s - 1, n - s
                    row = interpolate_scaled(order_values(m, n, [(r, s)]))
                    expected = (comb(a + b, a) * comb(c + d, c)
                                * factorial(a + d + 1) * factorial(b + c))
                    assert row[1] == expected, (m, n, r, s)
                    assert row[0] == 0 and min(row[1:]) > 0, (m, n, r, s)
                    cases += 1
                    coefficients += size
    print(f"One cross-relation: {cases} cases, {coefficients} positive coefficients.")

    for m, n, relations, known in [
        (22, 21, [(1, 17), (13, 18)], Fraction(-2098, 3179576907)),
        (28, 33, [(1, 27), (5, 33)], Fraction(-233, 872541560)),
    ]:
        row = interpolate_scaled(order_values(m, n, relations))
        assert Fraction(row[1], factorial(m + n)) == known
        assert row[0] == 0 and min(row[2:]) > 0
        print(f"Li–Rahmani's {m + n}-element benchmark: {known}.")


if __name__ == "__main__":
    main()
