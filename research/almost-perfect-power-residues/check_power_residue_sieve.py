"""Exact checks of the finite-field identities used in power_residue_sieve.md."""

from math import gcd, isqrt


def is_prime(n):
    return n > 1 and all(n % d for d in range(2, isqrt(n) + 1))


def phi(n):
    return sum(gcd(n, a) == 1 for a in range(1, n + 1))


def geometric_sum_mod(t, m, q):
    total = 0
    for _ in range(m):
        total = (total * t + 1) % q
    return total


def check():
    primes = [q for q in range(3, 500) if is_prime(q)]
    local_tests = 0
    root_tests = 0
    powers_tests = 0
    configurations = {
        2: (3, 5, 9),
        6: (7, 25, 49, 55),
        10: (11, 21),
        14: (15, 27),
        30: (31, 91),
    }
    for exponent, divisors in configurations.items():
        missing = [ell for ell in primes + [2] if exponent % ell == 0]
        for q in primes:
            if exponent % q == 0:
                continue
            powers = {pow(t, exponent, q) for t in range(1, q)}
            bad = [
                ell for ell in missing
                if 2 not in {pow(t, ell, q) for t in range(1, q)}
            ]
            for k in range(1, 2 * exponent + 1):
                if any(k % ell for ell in bad):
                    assert all(pow(2, k, q) * x % q != 1 for x in powers)
                    local_tests += 1
            for m in divisors:
                if m % q == 0:
                    continue
                zeros = {
                    t for t in range(q) if geometric_sum_mod(t, m, q) == 0
                }
                orders = {t for t in range(2, q) if pow(t, m, q) == 1}
                assert zeros == orders
                assert len(zeros) == sum(
                    phi(d) for d in range(2, m + 1)
                    if m % d == 0 and (q - 1) % d == 0
                )
                root_tests += 1
                e = (-pow(exponent, -1, m)) % m
                assert (exponent * e + 1) % m == 0
                for t in zeros:
                    assert geometric_sum_mod(t, exponent * e + 1, q) == 0
                    powers_tests += 1
    assert [t for t in range(2, 211) if pow(t, 7, 211) == 1] == [
        58, 123, 144, 148, 171, 199
    ]
    assert pow(2, 70, 211) != 1
    print(f"{local_tests} power obstructions, {root_tests} local root counts, "
          f"{powers_tests} geometric-sum divisibilities verified")


if __name__ == "__main__":
    check()
