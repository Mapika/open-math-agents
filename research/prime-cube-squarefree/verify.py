"""Count prime-cube plus composite squarefree representations up to an exact bound."""

from math import isqrt
from sys import argv


def counts(limit):
    prime = bytearray([1]) * (limit + 1)
    prime[:2] = bytes(2)
    squarefree = bytearray([1]) * (limit + 1)
    squarefree[0] = 0
    for p in range(2, isqrt(limit) + 1):
        if prime[p]:
            square = p*p
            prime[square::p] = bytes((limit-square)//p + 1)
            squarefree[square::square] = bytes(limit//square)
    composite = [n for n in range(4, limit+1) if squarefree[n] and not prime[n]]
    result = [0] * (limit+1)
    for p in range(2, limit+1):
        cube = p**3
        if cube > limit:
            break
        if prime[p]:
            for remainder in composite:
                if cube + remainder > limit:
                    break
                result[cube + remainder] += 1
    missing = {n for n in range(109, limit+1) if not result[n]}
    unresolved = missing.copy()
    for p in range(2, isqrt(limit)+1):
        if not prime[p]:
            continue
        power = p*p
        while power < limit:
            unresolved = {n for n in unresolved if not (
                n > power and squarefree[n-power] and not prime[n-power])}
            power *= p
    return result, sorted(unresolved)


if __name__ == '__main__':
    lim = int(argv[1]) if len(argv) > 1 else 1000000
    vals, all_power_misses = counts(lim)
    misses = [n for n in range(109, lim+1) if vals[n] == 0]
    print(len(misses), 'integers above 108 without a prime-cube representation through', lim)
    print('largest ten', misses[-10:])
    print('missing using all registered prime powers and remainders:', all_power_misses)
