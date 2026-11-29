"""Verify a composite passing the complete Fibonacci polynomial primality test."""
from math import isqrt, prod


def is_prime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n) + 1))


def local_table(n, p):
    h = (p - 1) // 2
    degree = (n - p) // 2
    j0 = degree % h
    last_possible = degree // (h + 1)
    length = max(0, 1 + (last_possible - j0) // h)
    coefficient = (-1)**j0 * (length % 2 if h % 2 else length)
    return j0, last_possible, length, coefficient


def fibonacci(n, x, p):
    f, g = 0, 1
    for _ in range(n):
        f, g = g, (x * g + f) % p
    return f


def main():
    n = 12_551_851_215_845_453
    primes = (19_739, 20_051, 31_713_677)
    assert prod(primes) == n and len(set(primes)) == len(primes)
    for p in primes:
        assert is_prime(p)
        j0, last, length, coefficient = local_table(n, p)
        residue = (n // p) % p
        assert residue * coefficient % p == 1
        print(p, residue, j0, last, length, coefficient)
    for p in range(3, 32, 2):
        if not is_prime(p):
            continue
        for q in range(1, 100, 2):
            n = p * q
            literal = sum(fibonacci(n, x, p) for x in range(p))
            assert (literal + local_table(n, p)[3]) % p == 0


if __name__ == "__main__":
    main()
