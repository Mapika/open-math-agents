"""Exhaust Murthy candidates with powerful part at most the supplied bound."""
from argparse import ArgumentParser
from bisect import bisect_right
from itertools import product
from math import isqrt


def primes_through(bound):
    sieve = bytearray([1]) * (bound + 1)
    sieve[:min(2, len(sieve))] = bytes(min(2, len(sieve)))
    for p in range(2, isqrt(bound) + 1):
        if sieve[p]:
            sieve[p*p::p] = bytes(len(sieve[p*p::p]))
    return [p for p, prime in enumerate(sieve) if prime]


def signature_sums(factors):
    minima = {}
    for exponents in product(*(range(e + 1) for _, e in factors)):
        signature = tuple(sorted(e for e in exponents if e))
        divisor = 1
        for (p, _), e in zip(factors, exponents):
            divisor *= p**e
        if divisor < minima.get(signature, divisor + 1):
            minima[signature] = divisor
    return sum(minima.values()), sum(d for s, d in minima.items() if len(s) == len(factors))


def verify(limit):
    prime_limit = isqrt(limit)
    primes = primes_through(prime_limit)
    stats = dict(cores=0, few_repeated=0, least_prime=0, large_full_sum=0,
                 searched_cores=0, prefixes=0, tail_nodes=0, largest_bound=0)
    hits = []

    def search_core(h, factors):
        nonlocal primes, prime_limit
        stats['cores'] += 1
        if len(factors) < 2:
            stats['few_repeated'] += 1
            return
        if factors[0][0] == 2 and factors[0][1] == max(e for _, e in factors):
            stats['least_prime'] += 1
            return
        F, G = signature_sums(factors)
        if 2*h <= G:
            stats['large_full_sum'] += 1
            return
        bound = max(F, 2*G) // (2*h - G)
        stats['largest_bound'] = max(stats['largest_bound'], bound)
        if bound > prime_limit:
            prime_limit = max(bound, 2*prime_limit)
            primes = primes_through(prime_limit)
        stats['searched_cores'] += 1
        largest = factors[-1][0]
        occupied = {p for p, _ in factors}
        small = [p for p in primes[:bisect_right(primes, min(bound, largest))] if p not in occupied]
        large = primes[bisect_right(primes, largest):bisect_right(primes, bound)]

        def tail(m, f, g, start):
            stats['tail_nodes'] += 1
            if f == 2*m:
                hits.append(m)
            for j in range(start, len(large)):
                q = large[j]
                # In every solution extending this state, its first new prime divides f.
                if f % q == 0:
                    tail(m*q, f+q*g, q*g, j+1)

        def prefix(m, chosen, start):
            stats['prefixes'] += 1
            f, g = signature_sums(factors + tuple((p, 1) for p in chosen)) if chosen else (F, G)
            tail(m, f, g, 0)
            for j in range(start, len(small)):
                prefix(m*small[j], chosen + (small[j],), j+1)
        prefix(h, (), 0)

    def generate(h, factors, start):
        search_core(h, factors)
        # Only primes at most sqrt(limit/h) can occur with exponent at least two.
        for j in range(start, bisect_right(primes, isqrt(limit//h))):
            q = primes[j]
            value, exponent = h*q*q, 2
            while value <= limit:
                generate(value, factors + ((q, exponent),), j+1)
                value *= q
                exponent += 1

    generate(1, (), 0)
    return stats, sorted(hits)


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('limit', type=int)
    args = parser.parse_args()
    if args.limit < 1:
        parser.error('limit must be positive')
    stats, hits = verify(args.limit)
    print('powerful part at most', args.limit)
    for key, count in stats.items():
        print(key, count)
    print('solutions outside earlier classifications', hits)
