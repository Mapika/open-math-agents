"""Compare both nearest-prime rules exactly for all integer bases through 50,000."""
from bisect import bisect_right
from math import isqrt


def primes_through(limit):
    sieve = bytearray([1]) * (limit + 1)
    sieve[:2] = bytes(2)
    for d in range(2, isqrt(limit) + 1):
        if sieve[d]:
            sieve[d*d::d] = bytes((limit-d*d)//d + 1)
    return sieve, [p for p in range(limit + 1) if sieve[p]]


def compare(limit=50_000):
    bound = isqrt(limit**3)
    sieve, primes = primes_through(2 * bound + 5)
    results = {"conflict": [], "root tie": [], "square tie": []}
    for q in range(2, limit + 1):
        k = q**3
        j = bisect_right(primes, isqrt(k))
        lo, hi = primes[j-1:j+1]
        root_test = 4*k - (lo + hi)**2
        square_test = 2*k - lo**2 - hi**2
        if root_test == 0:
            results["root tie"].append(q)
        if square_test == 0:
            results["square tie"].append(q)
        if root_test > 0 and square_test < 0:
            results["conflict"].append(q)
    for label, values in results.items():
        print(label, len(values), "first", values[:12], "prime bases", [q for q in values if sieve[q]])


if __name__ == "__main__":
    compare()
