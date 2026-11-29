"""Exact certificates for the two prime reciprocal series. Python 3, standard library."""
from fractions import Fraction as F
from math import isqrt


def eval_poly(coeffs, z):
    value = 0
    for coefficient in reversed(coeffs):
        value = z * value + coefficient
    return value


def progression(modulus, length):
    primes = []
    value = modulus - 1
    while len(primes) < length:
        if all(value % d for d in range(2, isqrt(value) + 1)):
            primes.append(value)
        value += modulus
    return primes


def check(modulus, radius, c, degree, limits):
    N = 600
    W = 10**65
    primes = progression(modulus, N)
    assert (c * W).denominator == 1
    target = [W, int(-c * W)]
    mult = []
    for j in range(degree + 1):
        rhs = target[j] if j < 2 else 0
        mult.append((rhs - sum(primes[i] * mult[j-i] for i in range(1, j+1))) // primes[0])

    prod = [0] * (N + degree)
    for i, h in enumerate(mult):
        for j, p in enumerate(primes):
            prod[i+j] += h * p
    for j, t in enumerate(target):
        prod[j] -= t
    finite = eval_poly(list(map(abs, prod)), radius) / W
    # q_j <= 10^10(j+1)^2. From j=N onward successive majorant
    # terms have ratio at most radius*((N+2)/(N+1))^2.
    tail = 10**10 * (N+1)**2 * radius**N / (1-radius*F(N+2,N+1)**2)
    err = finite + tail * eval_poly(list(map(abs, mult)), radius) / W
    margin = abs(c)*radius-1
    upper = {4:F(13,1000),6:F(1,1000)}[modulus]
    assert 0 < err < upper < margin
    signs = []
    for L in limits:
        x = 1 / L
        assert abs(x) <= radius
        val = eval_poly(primes, x)
        assert abs(val) > tail
        signs.append(1 if val > 0 else -1)
    assert signs[0]*signs[1] == -1
    print(f"mod {modulus}: norm < {upper}, boundary gap > {upper}, endpoint signs {signs}")


if __name__ == "__main__":
    check(4,F(74,100),F("-1.37081940585384451394472258560818825744769147"),
          100,(F("-1.37081940586"),F("-1.37081940585")))
    check(6,F(81,100),F("-1.24066419359798525565542786230683028084161371"),
          350,(F("-1.24066419360"),F("-1.24066419359")))
