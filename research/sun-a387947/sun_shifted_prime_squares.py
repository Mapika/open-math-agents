"""Compare Sun's two exact formulas with direct modular collisions."""

from collections import Counter
from math import comb, isqrt


def primes_up_to(bound):
    flags = bytearray([1]) * (bound + 1)
    flags[:2] = bytes(2)
    for p in range(2, isqrt(bound) + 1):
        if flags[p]:
            flags[p*p::p] = bytes((bound - p*p) // p + 1)
    return [p for p in range(bound + 1) if flags[p]]


def collision_count(n, primes):
    values = Counter()
    for p in primes:
        if p > n:
            break
        values[(p-1) ** 2 % n] += 1
    return sum(comb(count, 2) for count in values.values())


def main():
    primes = primes_up_to(100_000)
    prime_set = set(primes)
    for ell in primes[1:]:
        if ell**2 > 100_000:
            break
        number = sum(p in prime_set for p in range(ell+1, ell**2+1, ell))
        assert collision_count(ell**2, primes) == comb(number, 2)
    for ell in primes[1:]:
        if ell > 5000:
            break
        goldbach = sum(2*ell+2-p in prime_set for p in primes if p < ell+1)
        assert collision_count(2*ell, primes) == goldbach
    print('Odd prime squares through 100000 and twice odd primes through 10000 passed.')


if __name__ == '__main__':
    main()
