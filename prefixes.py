"""Check Perry's collision conjecture for prefix lengths at most 1,000.

Run with Python 3. No third-party dependencies. Each residue set represents
all exponents in an infinite tail, not just the exponents actually evaluated.
"""

from itertools import count
from math import isqrt


def first_primes(length):
    primes = []
    for p in count(2):
        if all(p % q for q in range(2, isqrt(p) + 1)):
            primes.append(p)
            if len(primes) == length:
                return primes


def periodic_prefixes(primes, modulus, period, start, wanted):
    # For each base, this one congruence propagates to every exponent >= start.
    assert all(pow(p, start, modulus) == pow(p, start + period, modulus)
               for p in primes)
    # Include 4,...,start-1 individually, followed by a complete period.
    totals = [0] * (start + period - 4)
    for n, p in enumerate(primes, 1):
        power = pow(p, 4, modulus)
        for j in range(len(totals)):
            totals[j] = (totals[j] + power) % modulus
            power = power * p % modulus
        if n in wanted:
            yield n, set(totals)


def possible_pairs(primes):
    owners = {}
    shared = {}
    pairs = set()
    for n, residues in periodic_prefixes(
            primes, 24332661675046528255685343795412383255600, 2520, 4,
            range(1, len(primes) + 1)):
        for value in residues:
            if value in owners:
                previous = shared.setdefault(value, [owners[value]])
                pairs.update((m, n) for m in previous)
                previous.append(n)
            else:
                owners[value] = n
    return pairs


def check_small_exponents(primes):
    # If one exponent is <= 3 the common sum is at most this bound.
    limit = sum(p ** 3 for p in primes)
    seen = {}
    collisions = []
    for k in range(1, limit.bit_length()):
        total = 0
        for n, p in enumerate(primes, 1):
            total += p ** k
            if total > limit:
                break
            if total in seen:
                collisions.append((total, seen[total], (n, k)))
            seen[total] = (n, k)
    assert collisions == [(160, (11, 1), (3, 3))]
    return limit, collisions


def main():
    primes = first_primes(1000)
    pairs = possible_pairs(primes)
    assert pairs == {(1, 513), (2, 794), (3, 723)}
    interested = {n for pair in pairs for n in pair}
    second = dict(periodic_prefixes(
        primes[:max(interested)], 25929719679827540828160, 12288, 14,
        interested))
    for m, n in pairs:
        assert second[m].isdisjoint(second[n])
    limit, collisions = check_small_exponents(primes)
    print("First-modulus surviving length pairs:", sorted(pairs))
    print("Second-modulus surviving pairs: none")
    print("Small-exponent exact cutoff and collisions:", limit, collisions)


if __name__ == "__main__":
    main()
