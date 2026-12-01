"""Independent recheck of the two A076614 bounds. Requires NumPy.

Run python3 review.py prefixes or python3 review.py values.
"""
import sys
from itertools import accumulate, combinations, groupby, takewhile
from math import isqrt, prod

import numpy as np


def sieve(top):
    flags = np.ones(top + 1, dtype=bool)
    flags[:2] = False
    for p in range(2, isqrt(top) + 1):
        if flags[p]:
            flags[p*p::p] = False
    return np.flatnonzero(flags)


def period(factors, start, step):
    # For q^e dividing the modulus, a multiple of q vanishes once k>=e.
    # For a unit, Euler's theorem gives the period checked here.
    for q, e in factors:
        assert all(q % d for d in range(2, isqrt(q) + 1))
        assert start >= e and step % ((q-1) * q**(e-1)) == 0
    return prod(q**e for q, e in factors)


def check_prefixes():
    primes = sieve(8000)[:1000].tolist()
    first = [(2, 4), (3, 3), (5, 2), (7, 2)] + [
        (p, 1) for p in (11,13,19,29,31,37,41,43,61,71,73,127,181,211,281,421,631,2521)]
    mod = period(first, 4, 2520)
    assert mod == 24332661675046528255685343795412383255600
    records = []
    for k in range(4, 2524):
        for length, prefix in enumerate(accumulate(pow(p, k, mod) for p in primes), 1):
            records.append((prefix % mod) * 1024 + length)
    records.sort()
    candidates = set()
    for _, items in groupby(records, lambda r: r // 1024):
        candidates.update(combinations(sorted({r % 1024 for r in items}), 2))
    assert candidates == {(1, 513), (2, 794), (3, 723)}
    second = [(2, 13), (3, 2)] + [(p, 1) for p in (5,7,13,17,97,193,257,769,12289)]
    mod = period(second, 13, 12288)
    assert mod == 25929719679827540828160
    lengths = sorted({n for pair in candidates for n in pair})
    residues = {n: set() for n in lengths}
    for k in range(4, 13 + 12288):
        prefix = list(accumulate(pow(p, k, mod) for p in primes[:lengths[-1]]))
        for n in lengths:
            residues[n].add(prefix[n-1] % mod)
    assert all(residues[n].isdisjoint(residues[m]) for n, m in candidates)
    bound = sum(p**3 for p in primes)
    all_values = sorted(s for k in range(1, bound.bit_length())
                        for s in takewhile(lambda v: v <= bound, accumulate(p**k for p in primes)))
    assert [a for a, b in zip(all_values, all_values[1:]) if a == b] == [160]
    print('Length bounds verified:', sorted(candidates), bound)


def check_values():
    limit = 10**18
    base = sieve(5_000_000).tolist()
    powers = []
    for k in range(2, limit.bit_length()):
        before = len(powers)
        powers.extend(takewhile(lambda v: v <= limit, accumulate(p**k for p in base)))
        assert len(powers) - before < len(base)
    assert len(set(powers)) == len(powers) == 262283
    targets = np.array(sorted(powers), dtype=np.int64)
    total, length, lo = 2, 1, 3
    block = 1 << 20
    hits = []
    while total <= limit:
        hi = lo + 2 * block
        assert isqrt(hi) <= base[-1]
        flags = np.ones(block, dtype=bool)
        for p in base[1:]:
            if p*p >= hi:
                break
            # Odd indices j satisfy lo+2j=0 mod p; preserve p itself.
            start = (-lo * ((p+1)//2)) % p
            if lo + 2*start == p:
                start += p
            flags[start::p] = False
        primes = lo + 2 * np.flatnonzero(flags)
        assert total + (hi - 1) * len(primes) < (1 << 63)
        sums = total + primes.cumsum()
        count = int(sums.searchsorted(limit, side='right'))
        if count:
            low, high = targets.searchsorted([total + 1, int(sums[count-1]) + 1])
            hits.extend(np.intersect1d(targets[low:high], sums[:count], assume_unique=True).tolist())
            total = int(sums[count-1])
            length += count
        if count < len(sums):
            assert (length, total, int(primes[count])) == (308313171, 999999995024982694, 6649205951)
            assert hits == [160]
            print('Value bound verified:', len(powers), length, total, primes[count], hits)
            return
        lo = hi


if __name__ == '__main__':
    {'prefixes': check_prefixes, 'values': check_values}[sys.argv[1]]()
