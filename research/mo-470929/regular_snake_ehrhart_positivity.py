"""Expand the signed falling-factorial sums in Wang's MO 470929 over the integers."""

def times_linear(coefficients, constant):
    return ([constant * coefficients[0]]
            + [constant * a + b for a, b in zip(coefficients[1:], coefficients)]
            + [coefficients[-1]])


def divide_linear(coefficients, constant):
    quotient = [coefficients[-1]]
    for coefficient in reversed(coefficients[1:-1]):
        quotient.append(coefficient - constant * quotient[-1])
    quotient.reverse()
    assert coefficients[0] == constant * quotient[0]
    return quotient


def check(max_n):
    previous, row = [], [1]
    tested = 0
    for n in range(1, max_n + 1):
        previous, row = row, [1] + [
            row[i - 1] + row[i] + previous[i - 1] for i in range(1, n)
        ] + [1]
        d = 2 * n + 2
        term = [1]
        for j in range(1, d + 1):
            term = times_linear(term, j)
        total = term[:]
        for i, weight in enumerate(row[1:]):
            term = times_linear(divide_linear(term, d - i), -i)
            total = [a + weight * b for a, b in zip(total, term)]
        assert len(total) == d + 1 and min(total) > 0, n
        tested += len(total)
    print(f"Strict positivity verified for {tested} coefficients through n = {max_n}.")


if __name__ == "__main__":
    check(200)
