"""Construct and verify the two-stage Honaker triangle at each requested size."""
from random import Random
from sys import argv

def triangular(n):
    return n * (n + 1) // 2

def lower(n):
    return max(((triangular(triangular(n) - triangular(n - j)) + j - 1) // j
                for j in range(1, n + 1)), default=0)

def triangle(n, seed):
    assert n >= 6
    s = n // 3
    owners = [i for i in range(s + 1, n + 1) for _ in range(i - 2)]
    Random(seed).shuffle(owners)
    sums = [0] * (n + 1)
    for v, i in enumerate(owners, start=1):
        sums[i] += v
    while True:
        changed = False
        for k in range(1, len(owners)):
            i, j = owners[k], owners[k-1]
            if sums[i] - sums[j] >= 2:
                sums[i] -= 1
                sums[j] += 1
                owners[k], owners[k-1] = j, i
                changed = True
        if not changed:
            break
    rows = [[] for _ in range(n+1)]
    for v, i in enumerate(owners, start=1):
        rows[i].append(v)
    M = len(owners)
    Q = lower(n) + 5*n + 7
    used = set(range(1, M+1))
    def complete(i, cutoff):
        d = Q - sum(rows[i])
        v = next(v for v in range(cutoff+1, cutoff+2*n+1)
                 if v not in used and d-v not in used and v < d-v)
        rows[i] += [v, d-v]
        used.update((v, d-v))
    for i in range(s+1, n+1):
        complete(i, M)
    for i in range(s, 1, -1):
        P = triangular(n) - triangular(i-1)
        for v in range(1, P):
            if len(rows[i]) == i-2:
                break
            if v not in used:
                rows[i].append(v)
                used.add(v)
        assert len(rows[i]) == i-2
        complete(i, P)
    rows[1] = [Q]
    assert all(len(rows[i]) == i and sum(rows[i]) == Q for i in range(1, n+1))
    assert len({v for r in rows for v in r}) == triangular(n)
    return rows

if __name__ == "__main__":
    upper = int(argv[1]) if len(argv) > 1 else 40
    for n in range(6, upper+1):
        for seed in range(3):
            triangle(n, seed)
    print(f"Verified 3 constructions at each size from 6 through {upper}.")
