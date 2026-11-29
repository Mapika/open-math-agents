"""Exact seed certificates and numerical checks of the polynomial lift."""
from math import isqrt

def step(n):
    c = isqrt(n - 1) + 1 if n else 0
    return c * (c*c - n)

def iterate(n, steps):
    for _ in range(steps):
        n = step(n)
    return n

def period(n):
    x = step(n)
    k = 1
    while x != n:
        assert x > 0
        x = step(x)
        k += 1
    return k

assert iterate(2222, 2) == 2079 and period(2079) == 38
assert iterate(2223, 3) == 5832 and period(5832) == 6
for x in range(5, 100001):
    y = x*x + x + 2
    assert step(y) == x*x-1 and iterate(y, 2) == x
    assert step(y+1) == (x+1)*(x-2)
    assert iterate(y+1, 2) == x*(x+2) and iterate(y+1, 3) == x+1
print("Positive seed cycles have periods 38 and 6. All five lift transitions verified for 5 ≤ x ≤ 100000.")
