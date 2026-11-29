"""Check the inverse Carmichael fibers and finite Hall obstructions in the paper."""
from math import gcd, isqrt, lcm

FIRST_SURVIVOR = 345600
SOURCE_TERMS = [
    3, 5, 6, 9, 10, 12, 13, 15, 16, 20, 21, 24, 30, 35, 39, 40, 45, 60,
    63, 65, 80, 91, 105, 117, 120, 195, 240, 273, 315, 455, 585, 819, 1365, 4095,
]


def factor(n):
    result = []
    d = 2
    while d * d <= n:
        e = 0
        while n % d == 0:
            n //= d
            e += 1
        if e:
            result.append((d, e))
        d += 1
    if n > 1:
        result.append((n, 1))
    return result


def prime_power_exponent(p, e):
    if p == 2 and e >= 3:
        return 2 ** (e - 2)
    return (p - 1) * p ** (e - 1)


def inverse_fiber(m):
    moduli = [(1, 1)]
    for p in range(2, m + 2):
        if factor(p) != [(p, 1)]:
            continue
        choices = [(1, 1)]
        e = 1
        while m % prime_power_exponent(p, e) == 0:
            choices.append((p**e, prime_power_exponent(p, e)))
            e += 1
        moduli = [(k * u, lcm(order, v)) for k, order in moduli for u, v in choices]
    return sorted(k for k, order in moduli if k > 2 and order == m)


def least_maximal_unit(k, m):
    for a in range(2, k):
        if gcd(k, a) == 1 and all(pow(a, m // p, k) != 1 for p, _ in factor(m)):
            return a
    raise AssertionError((k, m))


def check_small_fibers():
    found = []
    base_three = []
    for m in range(2, 13, 2):
        hits = []
        for k in inverse_fiber(m):
            a = least_maximal_unit(k, m)
            if factor(a**m - 1)[-1][0] == factor(m + 1)[-1][0]:
                hits.append(k)
                if a == 3:
                    base_three.append(k)
        print(f"lambda {m}: {hits}")
        found.extend(hits)
    assert sorted(found) == SOURCE_TERMS
    assert sorted(base_three) == [10, 16, 20, 40, 80]


def prime_table(limit):
    prime = bytearray(b'\x01') * (limit + 1)
    prime[0] = prime[1] = 0
    for d in range(2, isqrt(limit) + 1):
        if prime[d]:
            prime[d*d::d] = bytes((limit - d*d) // d + 1)
    return prime


def divisors_above_two(m):
    values = set()
    for j in range(1, isqrt(m) + 1):
        if m % j == 0:
            values.update((j, m // j))
    return sorted((j for j in values if j > 2), reverse=True)


def hall_certificate(m, prime):
    """Return either a deficient left set or a covering matching."""
    if not prime[m + 1]:
        return {m}, None
    if not prime[m // 2 + 1]:
        return {m, m // 2}, None
    assigned = {}
    for d in divisors_above_two(m):
        parent = {d: None}
        right = set()
        pending = [d]
        end = None
        while pending and end is None:
            a = pending.pop()
            for r in range(a + 1, m + 2, a):
                if not prime[r] or r in right:
                    continue
                right.add(r)
                if r not in assigned:
                    end = (r, a)
                    break
                other = assigned[r]
                if other not in parent:
                    parent[other] = (r, a)
                    pending.append(other)
        if end is None:
            return set(parent), None
        while end is not None:
            r, a = end
            assigned[r] = a
            end = parent[a]
    return None, assigned


def check_hall_range():
    prime = prime_table(FIRST_SURVIVOR + 1)
    largest = count = 0
    for m in range(14, FIRST_SURVIVOR, 2):
        left, _ = hall_certificate(m, prime)
        assert left and all(d > 2 and m % d == 0 for d in left)
        # Reconstruct the complete neighborhood, independently of the search path.
        neighbors = {r for d in left for r in range(d + 1, m + 2, d) if prime[r]}
        assert len(neighbors) < len(left)
        largest = max(largest, len(left))
        count += 1
    assert (count, largest) == (172793, 6)
    left, matching = hall_certificate(FIRST_SURVIVOR, prime)
    assert left is None
    assert sorted(matching.values(), reverse=True) == divisors_above_two(FIRST_SURVIVOR)
    assert all(prime[r] and r <= FIRST_SURVIVOR + 1 and (r - 1) % d == 0
               for r, d in matching.items())
    print(f"{count} strict Hall obstructions, largest left set {largest}.")
    print(f"Matching at {FIRST_SURVIVOR} covers all {len(matching)} divisors greater than 2.")


if __name__ == "__main__":
    check_small_fibers()
    check_hall_range()
