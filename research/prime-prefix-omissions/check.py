"""Verify the small distinct-Goldbach cases needed alongside the published record."""
from math import isqrt


def sieve(limit):
    prime = [True] * (limit + 1)
    prime[:2] = [False, False]
    for p in range(2, isqrt(limit) + 1):
        if prime[p]:
            for multiple in range(p * p, limit + 1, p):
                prime[multiple] = False
    return prime


bound = 2 * 9781
prime = sieve(bound)
for even in range(8, bound + 1, 2):
    assert any(prime[p] and prime[even - p] for p in range(2, even // 2))
for deficit, omitted in enumerate([(), (1,), (2,), (3,), (1, 3), (5,), (1, 5), (7,)]):
    assert sum(omitted) == deficit and len(set(omitted)) == len(omitted)
    assert all(value == 1 or prime[value] for value in omitted)
print(f"Checked every even integer from 8 through {bound} and every deficit below 8.")
