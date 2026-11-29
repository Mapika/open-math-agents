"""Rigorous finite seed for the 2-Golomb disproof. Needs python-flint >= 0.8."""
from bisect import bisect_left
from flint import arb, ctx

ctx.prec = 144
alpha = arb(2).sqrt() - 1
c = (2 + arb(2).sqrt()) ** (1 / (2 + arb(2).sqrt()))
L, U = 2**54, 2**90
N = 100_000
# end[k] is the last position of run k. Store also the two weighted
# sums of the sequence through that position, so B(m) costs one lookup.
end, mass, moment = [0], [0], [0]
partial = endpoint = 0
for k in range(1, N + 1):
    value = 1 if k == 1 else bisect_left(end, k)
    assert value <= k
    partial += value
    endpoint += partial
    old = end[-1]
    length = endpoint - old
    mass.append(mass[-1] + k * length)
    moment.append(moment[-1] + k * (old + endpoint + 1) * length // 2)
    end.append(endpoint)


def B(k):
    if k == 0:
        return 0
    r = bisect_left(end, k)
    assert 1 <= r < len(end)
    t = k - end[r - 1]
    return (k + 1) * mass[r - 1] - moment[r - 1] + r * t * (t + 1) // 2


def value(n):
    assert 0 < n <= B(end[-1])
    lo, hi = 1, end[-1]
    while lo < hi:
        mid = (lo + hi) // 2
        if B(mid) < n:
            lo = mid + 1
        else:
            hi = mid
    return lo


first, last = value(L), value(U)
assert B(first - 1) < L <= B(first) and B(last - 1) < U <= B(last)
k = first
checks = 0
min_cert = arb(1)
while k <= last:
    hi = min(k + k // 20_000, last)
    # For every index n in these runs, a(n)>=k and n<=B(hi).
    ratio = arb(k) / (c * arb(B(hi)) ** alpha)
    assert ratio > arb(10001) / 10000
    if ratio < min_cert or checks == 0:
        min_cert = ratio
    checks += 1
    k = hi + 1
print(f"{checks} rigorous block comparisons; run indices {first} through {last}; "
      f"minimum block lower bound {min_cert}.")
