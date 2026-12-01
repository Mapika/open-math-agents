"""Reproduce the two-prime tables in factor-count.md with ordinary integers."""



def prime_powers(n):
    p = 2
    while p * p <= n:
        power = 1
        while n % p == 0:
            power *= p
            n //= p
        if power > 1:
            yield p, power
        p += 1
    if n > 1:
        yield n, n


def components(n, after=1):
    for prime, full_power in prime_powers(n):
        if prime > after:
            power = prime
            while power <= full_power:
                yield prime, power
                power *= prime


def candidates(first_cap, last_cap):
    yield 1
    for p, first in components(first_cap):
        yield first
        for _, second in components(last_cap(first), after=p):
            yield first * second


def is_term(k):
    return (pow(2, k, k) + 2) % k == 0 and (pow(2, k, k - 1) + 1) % (k - 1) == 0


for label, values, term in (
    ("u", candidates(33, lambda m: 2 ** (2 * m - 1) + 1), lambda u: 2 * u),
    ("t", candidates(65, lambda m: 2 ** (m + 1) + 1), lambda t: t + 1),
):
    values = sorted(values)
    hits = [term(v) for v in values if is_term(term(v))]
    assert hits == [2, 6, 66]
    print(label, values, hits)
