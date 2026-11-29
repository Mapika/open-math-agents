"""Exclude every even Carmichael exponent m between 345600 and 1000000."""
from functools import lru_cache
from math import gcd, isqrt, prod

FIRST = 345600
LAST = 1000000
BOUND = 1000
EXPECTED = [345600, 600600, 909216]


def prime_sieve(limit):
    prime = bytearray(b'\1') * (limit + 1)
    prime[0] = prime[1] = 0
    for p in range(2, isqrt(limit) + 1):
        if prime[p]:
            prime[p*p::p] = bytes((limit - p*p) // p + 1)
    return prime


def divisors(n):
    ds = set()
    for d in range(1, isqrt(n) + 1):
        if n % d == 0:
            ds.update((d, n // d))
    return sorted(ds, reverse=True)


def hall_test(m, prime):
    """Return a checkable deficient set or distinct prime representatives."""
    if not prime[m+1]:
        return {m}, {}
    if not prime[m//2+1]:
        return {m, m//2}, {}
    matching = {}
    for d in divisors(m):
        if d <= 2:
            break
        left, right = set(), set()

        def augment(x):
            left.add(x)
            for r in range(x+1, m+2, x):
                if not prime[r] or r in right:
                    continue
                right.add(r)
                if r not in matching or augment(matching[r]):
                    matching[r] = x
                    return True
            return False

        if not augment(d):
            return left, {}
    return set(), matching


def prime_power_exponent(p, e):
    if p == 2 and e >= 3:
        return 2 ** (e - 2)
    return (p - 1) * p**(e - 1)


def check_uniform_base_bound(m, prime):
    ds = divisors(m)
    allowed = [d + 1 for d in ds if prime[d + 1]]
    radical = prod(allowed)
    test_bases = [a for a in range(2, BOUND+1) if gcd(a, radical) == 1]
    groups = []
    component_counts = []
    for ell in sorted(d for d in ds if prime[d]):
        ell_power = ell
        while m % (ell_power * ell) == 0:
            ell_power *= ell
        masks = []
        for r in allowed:
            e = 1
            while m % prime_power_exponent(r, e) == 0:
                if prime_power_exponent(r, e) % ell_power == 0:
                    # Smallest r^e where the local exponent supplies the full ell-part.
                    modulus = r**e
                    mask = sum(1 << i for i, a in enumerate(test_bases)
                               if pow(a, m//ell, modulus) != 1)
                    masks.append(mask)
                    break
                e += 1
        assert masks
        groups.append(masks)
        component_counts.append(len(masks))

    @lru_cache(None)
    def every_intersection_nonempty(j, available):
        if available == 0:
            return False
        if j == len(groups):
            return True
        # No remaining choice can eliminate more than the sum of the worst
        # individual exclusions. A surviving bit labels one valid common base.
        removed = sum(max((available & ~mask).bit_count() for mask in axis)
                      for axis in groups[j:])
        if removed < available.bit_count():
            return True
        return all(every_intersection_nonempty(j+1, available & mask)
                   for mask in groups[j])

    assert every_intersection_nonempty(0, (1 << len(test_bases)) - 1)
    assert prime[m+1]
    assert all(pow(a, m, (m+1)**2) != 1 for a in range(2, BOUND+1))
    print(m, "candidate bases", len(test_bases), "local choices", component_counts,
          "covered tuples", prod(component_counts))


def main():
    prime = prime_sieve(LAST + 1)
    survivors = []
    for m in range(FIRST, LAST+1, 2):
        left, matching = hall_test(m, prime)
        if left:
            assert all(d > 2 and m % d == 0 for d in left)
            neighbors = {r for d in left for r in range(d+1, m+2, d) if prime[r]}
            assert len(neighbors) < len(left)
        else:
            targets = [d for d in divisors(m) if d > 2]
            assert sorted(matching.values(), reverse=True) == targets
            assert all(prime[r] and r <= m+1 and (r-1) % d == 0 for r, d in matching.items())
            survivors.append(m)
    assert survivors == EXPECTED
    for m in survivors:
        check_uniform_base_bound(m, prime)
    print("All", len(range(FIRST, LAST+1, 2)), "even exponents excluded.")


if __name__ == "__main__":
    main()
