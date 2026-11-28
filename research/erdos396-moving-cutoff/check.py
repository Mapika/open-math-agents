"""Finite checks of the carry-free approximation and of the CRT pair bound."""
from itertools import combinations
from math import isqrt, log1p

def primes(bound):
    return [p for p in range(2, bound + 1) if all(p % d for d in range(2, isqrt(p) + 1))]

def valuation(n, p):
    e = 0
    while n % p == 0:
        n //= p
        e += 1
    return e

def carries(n, p):
    count = carry = 0
    while n:
        n, digit = divmod(n, p)
        carry = int(2 * digit + carry >= p)
        count += carry
    return count

def check(x, d, shifts):
    eligible = [p for p in primes(isqrt(x)) if p ** d <= x and p > 2 * max(shifts)]
    sets = {}
    shells = {}
    for p in eligible:
        j = 0
        while p ** (j + 1) <= x:
            j += 1
        shells[p] = j
        for s in shifts:
            selected = set()
            for n in range(p + s, x + 1, p):
                if n <= max(shifts):
                    continue
                count = carries(n, p)
                demand = sum(valuation(n - t, p) for t in shifts)
                if count == 0:
                    selected.add(n)
                if (count < demand) != (count == 0):
                    assert (n - s) % (p*p) == 0
            sets[p, s] = selected
            assert len(selected) * p**j <= 2*x*((p+1)//2)**(j-1)
    for (p,s),(q,t) in combinations(sets,2):
        overlap = len(sets[p,s] & sets[q,t])
        if p == q:
            assert overlap == 0
        else:
            a,b = shells[p]//2, shells[q]//2
            assert overlap*p**a*q**b <= 2*x*((p+1)//2)**(a-1)*((q+1)//2)**(b-1)
    print(f"X={x}, shifts={shifts}: checked {len(sets)} events")

if __name__ == '__main__':
    check(65536, 4, (0, 1))
    check(160000, 4, (0, 2, 3))
    for d in (10, 50, 100, 1000):
        scaled_mean = 36*d*sum(2.**(-h)*log1p(1/(d+h)) for h in range(80))
        print(f"d={d}, scaled mean for 18 shifts: {scaled_mean:.8f}")
