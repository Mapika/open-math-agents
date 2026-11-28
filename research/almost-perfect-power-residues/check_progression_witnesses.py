"""Finite examples for the prime-elimination lemma in excluded_exponent_progressions.md."""

from math import gcd, isqrt, lcm


def primes_upto(n):
    sieve = bytearray([1]) * (n + 1)
    sieve[:2] = bytes(2)
    for p in range(2, isqrt(n) + 1):
        if sieve[p]:
            sieve[p*p::p] = bytes((n - p*p) // p + 1)
    return [p for p in range(2, n + 1) if sieve[p]]


def multiplicative_order(p, q, small_primes):
    d = q - 1
    remaining = d
    for t in small_primes:
        if t * t > remaining:
            break
        if remaining % t == 0:
            while remaining % t == 0:
                remaining //= t
            while d % t == 0 and pow(p, d // t, q) == 1:
                d //= t
    if remaining > 1:
        while d % remaining == 0 and pow(p, d // remaining, q) == 1:
            d //= remaining
    assert pow(p, d, q) == 1
    return d


def main():
    primes = primes_upto(300_000)
    bases = [p for p in primes if 2 < p <= 101]
    for s in (2, 5):
        L = lcm(2, s)
        moduli = [q for q in primes if q % 8 == 3] if s == 2 else [
            q for q in primes if q % 4 == 3 and q % (s*s) == 1 + s
            and pow(2, (q-1) // s, q) != 1
        ]
        triples = []
        for p in bases:
            q = next(q for q in moduli if q > p and pow(p, (q-1)//L, q) == 1)
            order = multiplicative_order(p, q, primes)
            assert gcd(order, L) == 1 and order > 1
            assert pow(2, (q-1)//s, q) != 1
            triples.append((p, q, order))
        modulus = lcm(L+1, *(d for _, _, d in triples))
        assert gcd(modulus, L) == 1
        for p, q, _ in triples:
            assert ((pow(p, modulus, q) - 1) * pow(p-1, -1, q)) % q == 0
        print(f"L={L}: eliminated {len(bases)} odd primes through 101, "
              f"largest auxiliary prime {max(q for _, q, _ in triples)}, M={modulus}")
        print(f"Sample including p=s if odd: {triples[0 if s == 2 else bases.index(s)]}")


if __name__ == "__main__":
    main()
