"""Verify the four ECPP chains, every gap and both square sums with Python 3.8+."""

import json
from math import gcd, isqrt
from pathlib import Path

HERE = Path(__file__).resolve().parent


def require(ok, message):
    if not ok:
        raise ValueError(message)


def add(P, Q, n, a):
    if P is None:
        return Q
    if Q is None:
        return P
    x, y = P
    X, Y = Q
    if x == X:
        if (y + Y) % n == 0:
            return None
        require(y == Y, "ambiguous ordinate in elliptic addition")
        slope = (3 * x * x + a) * pow(2 * y, -1, n) % n
    else:
        slope = (Y - y) * pow(X - x, -1, n) % n
    u = (slope * slope - x - X) % n
    return u, (slope * (x - u) - y) % n


def multiply(k, P, n, a):
    R = None
    while k:
        if k & 1:
            R = add(R, P, n, a)
        k //= 2
        if k:
            P = add(P, P, n, a)
    return R


def trial_prime(n):
    return n == 2 or (n > 2 and n % 2 and
                      all(n % d for d in range(3, isqrt(n) + 1, 2)))


def verify_chain(candidate, cert):
    require(bool(cert), "missing primality chain")
    for n, trace, cofactor, a, (x, y) in cert:
        require(n == candidate and n > 3 and gcd(n, 6) == 1, "invalid chain link")
        require(cofactor > 0, "nonpositive cofactor")
        q, remainder = divmod(n + 1 - trace, cofactor)
        require(remainder == 0 and q > 2 * isqrt(n) + 1, "order bound failed")
        b = (y * y - x**3 - a * x) % n
        require(gcd(4 * a**3 + 27 * b**2, n) == 1, "singular curve")
        P = (x % n, y % n)
        T = multiply(cofactor, P, n, a)
        require(T is not None and multiply(q, T, n, a) is None, "point order failed")
        candidate = q
    require(trial_prime(candidate), "composite chain terminus")


def main():
    data = json.loads((HERE / "candidate.json").read_text())
    p = int(data["p"])
    offsets = data["offsets"]
    require(offsets == [0, 18, 228, 338], "unexpected offsets")
    primes = [p + d for d in offsets]
    for i, n in enumerate(primes):
        cert = json.loads((HERE / f"prime{i}.cert").read_text())
        verify_chain(n, cert)
        print(f"Verified p + {offsets[i]} using {len(cert)} elliptic curves.")
    for n in range(primes[0], primes[-1] + 1):
        if n not in primes:
            require(pow(2, n - 1, n) != 1, "unproved compositeness")
    A = int(data["two_sum_sqrt"])
    B = int(data["four_sum_sqrt"])
    require(A**2 == sum(primes[:2]) and B**2 == sum(primes), "square identities failed")
    a, b = int(data["pell_a"]), int(data["pell_b"])
    require(A == 2*a and B == 2*b and b*b - 2*a*a == data["norm"] == 137, "Pell identity failed")
    x, y = 14, 23
    for _ in range(116):
        x, y = 3 * x + 2 * y, 4 * x + 3 * y
    require((x, y) == (a, b) and p == 2*a*a - 9, "wrong Pell orbit")
    print("Verified all 335 compositeness witnesses and both square identities.")


if __name__ == "__main__":
    main()
