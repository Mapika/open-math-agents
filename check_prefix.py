"""Certify the first discrepancy for every integer a = 9 + t, t >= 0."""


def add(*polynomials):
    length = max(map(len, polynomials))
    result = [0] * length
    for p in polynomials:
        for i, coefficient in enumerate(p):
            result[i] += coefficient
    while len(result) > 1 and result[-1] == 0:
        result.pop()
    return result


def neg(p):
    return [-coefficient for coefficient in p]


def mul(p, q):
    result = [0] * (len(p) + len(q) - 1)
    for i, x in enumerate(p):
        for j, y in enumerate(q):
            result[i + j] += x * y
    return result


def certify():
    a = [9, 1]
    terms = []
    for n in range(19):
        def lag(k):
            return terms[n - k] if n >= k else [0]

        numerator = a if n == 0 else [int(n == 1) - int(n in (2, 4, 22))]
        current = add(numerator, mul([8, 1], lag(1)), lag(2),
                      neg(lag(3)), neg(lag(5)), neg(lag(23)))
        if n >= 2:
            # The true next value equals the candidate at n < 18 and is one less at 18.
            predicted = add(current, [-int(n == 18)])
            remainder = add(mul(lag(1), lag(1)), neg(mul(lag(2), predicted)))
            slack = add(lag(2), neg(remainder))
            assert min(remainder) >= 0
            assert min(slack) >= 0 and slack[0] > 0
        terms.append(current)

    defect = add(mul(terms[16], terms[18]), neg(mul(terms[17], terms[17])))
    print('c16*c18 - c17^2, coefficients in a-9:', defect)


if __name__ == '__main__':
    certify()
