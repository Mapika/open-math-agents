"""Exclude six distinct endpoints when both 3 and 5 occur to arbitrary powers.
Run with mixed_forms.cpp and the shared five-endpoint and support scripts.
"""
from collections import defaultdict
from itertools import combinations, permutations, product
import subprocess, tempfile
from mixed_five_endpoints import canonical, forced, split, subtract, measure, dot
from support_bound import residual
from ctypes import CDLL, c_int
from functools import cache
from array import array
from pathlib import Path
library = None
assert c_int.__name__ == "c_int" and array("i").itemsize == 4

def int_array(xs):
    a = array('i', xs)
    return (c_int * len(a)).from_buffer(a)

def flatten(v):
    return (i for a in v for i in a)

def scalar(f, p):
    """Trace, augmentation and short-sum obstructions for a scalar equation."""
    s = [c for v, c in f]
    n = len(s)
    pos = sum((x for x in s if x > 0))
    neg = pos - sum(s)
    if p and (pos - neg) % p or (not p and n < 5 and (pos - neg) % 3) or (n <= 2 and pos != neg):
        return False
    k = p or 3
    return k * max(s) <= pos + (k - 1) * neg and -k * min(s) <= neg + (k - 1) * pos

def possible(primes, P, E, old=None):
    """False certifies that the equations P and comparisons E are incompatible."""
    if any((f and (not scalar(f, primes[0] if len(primes) == 1 else 0)) for f in P)):
        return False
    S = canonical(P, E)
    if isinstance(S, bool):
        return S
    if old is not None:
        assert measure(*S) < old
    return search(primes, *S)

@cache
def search(primes, P, E):
    if len(primes) == 2:
        for p in primes:
            if all((sum((c for _, c in f)) % p == 0 for f in P)) and search((p,), P, E):
                return True
    old = measure(P, E)
    r = len(P[0][0][0])
    F = forced(P)
    if any((e in F or tuple((-x for x in e)) in F for e in E)):
        return False
    P = sorted(P, key=len)
    assert all((sum((abs(c) for _, c in f)) < 1000000 for f in P))
    assert 1 <= r <= 5 and len(P) < 1000000 and (sum(map(len, P)) < 1000000)
    groups = {}
    starts_at = [0]
    for f in P:
        starts_at.append(starts_at[-1] + len(f))
    offsets = int_array(starts_at)
    exponents = int_array(flatten((v for f in P for v, c in f)))
    coefficients = int_array((c for f in P for v, c in f))
    forced_rows = int_array(flatten(F))
    comparison_rows = int_array(flatten(E))
    # Screen each primary separately before pairing feasible higher-order forms.
    for p in primes:
        q = next((x for x in primes if x != p), 0)
        lim = p ** r
        out = (c_int * lim)()
        library.screen(p, q, r, len(P), offsets, exponents, coefficients, forced_rows, len(F), comparison_rows, len(E), out)
        high_forms = []
        for code, k in enumerate(out):
            if not k:
                continue
            u = tuple((code // p ** i % p for i in range(r)))
            if k & 2:
                high_forms.append(u)
            if k & 1:
                if not q:
                    return True
                live = [e for e in E if dot(u, e) % p == 0]
                if possible((q,), [b for f in P for b in subtract(split(f, u, p))], live):
                    return True
        groups[p] = high_forms
    if len(primes) == 1:
        p = primes[0]
        for u in groups[p]:
            if possible(primes, [b for f in P for b in split(f, u, p) if b], [e for e in E if dot(u, e) % p == 0], old):
                return True
    else:
        p, q = primes
        for u in groups[p]:
            if not groups[q]:
                break
            B = [b for f in P for b in split(f, u, p) if b]
            remaining = [e for e in E if dot(u, e) % p == 0]
            for h in groups[q]:
                if possible(primes, [g for b in B for g in split(b, h, q) if g], [e for e in remaining if dot(h, e) % q == 0], old):
                    return True
    return False

def starts():
    moves = [tuple((2 * i + (j ^ w) for i, w in zip(g, ss) for j in (0, 1))) for g in permutations(range(3)) for ss in product(range(2), repeat=3)]
    assert all(({tuple((v[i] for i in g)): c for v, c in F.items()} == F for g in moves))

    def norm(y, p):
        v = tuple(((i - y[0]) % p for i in y))
        u = pow(next((i for i in v if i)), -1, p)
        return tuple((i * u % p for i in v))

    def reps(p, G):
        ds = [(0,) * (i + 1) + (1,) + t for i in range(5) for t in product(range(p), repeat=4 - i)]
        return sorted({min((norm([y[i] for i in g], p) for g in G)) for y in ds})
    for y in reps(3, moves):
        G = [g for g in moves if norm([y[i] for i in g], 3) == y]
        for z in reps(5, G):
            yield (y, z)

def inequalities(y, z):
    return [tuple((int(k == a) - int(k == b) for k in range(1, 6))) for a, b in combinations(range(6), 2) if y[a] == y[b] and z[a] == z[b]]

def first(y, z):
    B = defaultdict(list)
    for m, c in F.items():
        B[dot(m, y) % 3, dot(m, z) % 5].append((m[1:], c))
    return possible((3, 5), list(B.values()), inequalities(y, z))

def second(y, z):
    anchor = next((i for i, v in enumerate(z) if v))
    free = [i for i in range(1, 6) if i != anchor]
    for ds in product(range(5), repeat=4):
        b = list(z)
        for i, t in zip(free, ds):
            b[i] += 5 * t
        groups = defaultdict(lambda: [[] for _ in range(5)])
        for m, c in F.items():
            h = dot(m, b) % 25
            groups[dot(m, y) % 3, h % 5][h // 5].append((m[1:], c))
        E = inequalities(y, b)
        exact = possible((3,), [f for B in groups.values() for f in subtract(B)], E)
        higher = possible((3, 5), [f for B in groups.values() for f in B if f], E)
        if exact or higher:
            assert tuple(b) == z and set(z) == {0, 1}
            low = [dot(m, z) for m in F]
            assert max(low) - min(low) < 20
        yield (exact, higher)
        if search.cache_info().currsize > 5000:
            search.cache_clear()
if __name__ == '__main__':
    F = residual()
    assert len(F) == 657 and all((sum(m) == 0 for m in F))
    with tempfile.TemporaryDirectory() as tmp:
        so = Path(tmp) / 'mixed_forms.so'
        subprocess.run(['c++', '-std=c++17', '-O3', '-shared', '-fPIC', str(Path(__file__).with_name('mixed_forms.cpp')), '-o', str(so)], check=True)
        library = CDLL(str(so))
        survivors = []
        seen = 0
        for y, z in starts():
            seen += 1
            if first(y, z):
                survivors.append((y, z))
            if search.cache_info().currsize > 5000:
                search.cache_clear()
        assert seen == 2593 and len(survivors) == 7
        print('Joint orbits:', seen, 'survive:', len(survivors), flush=True)
        total = exact = higher = 0
        for y, z in survivors:
            count = list(second(y, z))
            exponents = sum((a for a, b in count))
            hi = sum((b for a, b in count))
            assert len(count) == 625 and exponents == hi == 1
            print(y, z, 'at 25:', exponents, 'above 25:', hi, flush=True)
            total += len(count)
            exact += exponents
            higher += hi
        print('Quinary lifts:', total, 'at 25:', exact, 'above 25:', higher)
