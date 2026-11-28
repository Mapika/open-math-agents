"""Exact finite checks for the four linear prime forms in the accompanying note."""

from math import gcd, isqrt, prod


def prime(n):
    if n < 2 or n % 2 == 0:
        return n == 2
    return all(n % divisor for divisor in range(3, isqrt(n) + 1, 2))


def sigma(n):
    return sum(
        divisor + (n // divisor if divisor * divisor != n else 0)
        for divisor in range(1, isqrt(n) + 1)
        if n % divisor == 0
    )


def forms(d, t):
    m = 3 * d
    a, b = d * (m - 1), d * m - 1
    x0 = (2 - d) * pow(a, -1, b) % b
    y0 = (a * x0 + d - 2) // b
    x, y = x0 + b * t, y0 + a * t
    return d * m * x - 1, y - 1, x - 1, m * y - 1


def check():
    for d in range(2, 302, 2):
        for modulus in filter(prime, range(2, 60)):
            assert any(prod(forms(d, t)) % modulus for t in range(modulus))

    for d, t in [(6, 1149), (120, 11834)]:
        p, q, r, s = forms(d, t)
        assert min(p, q, r, s) > d and p != q and r != s
        assert all(map(prime, (p, q, r, s)))
        for h in (1, 2, 3, 7):
            n = h * p * q
            assert n + h == h * d * r * s
            assert gcd(h, p * q) == gcd(h * d, r * s) == 1
            sigma_n = sigma(h) * (p + 1) * (q + 1)
            sigma_next = sigma(h * d) * (r + 1) * (s + 1)
            assert sigma_next * d * sigma(h) == sigma_n * sigma(h * d)
            if gcd(h, d) == 1:
                assert sigma_next == (sigma(d) // d) * sigma_n
        print(f"d={d}, t={t}, n={p*q}, prime factors={(p, q, r, s)}")

    assert [sigma(d) // d for d in (6, 120, 30240)] == [2, 3, 4]
    assert all(sigma(d) % d == 0 for d in (6, 120, 30240))


if __name__ == "__main__":
    check()
