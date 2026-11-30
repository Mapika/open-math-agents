"""Verify the finite order-13² and order-13³ implications for the six-chord residual.

Run python3 fiber13.py from any directory with Python 3.8+ and a C++17 compiler.
"""
from collections import Counter
from itertools import combinations, permutations, product
from pathlib import Path
import subprocess
import tempfile


def combine(*terms):
    result = Counter()
    for sign, poly in terms:
        for exponent, coefficient in poly.items():
            result[exponent] += sign * coefficient
    return {a: c for a, c in result.items() if c}


def multiply(left, right):
    result = Counter()
    for a, c in left.items():
        for b, d in right.items():
            result[a + b] += c * d
    return result


def determinant(columns):
    terms = []
    for indices in permutations(range(3)):
        inversions = sum(i > j for i, j in combinations(indices, 2))
        factors = [col[row] for col, row in zip(columns, indices)]
        terms.append(((-1)**inversions, multiply(multiply(*factors[:2]), factors[2])))
    return combine(*terms)


def coefficients():
    # Encode a six-variable Laurent exponent in base 32. Each final coordinate
    # lies in [-6,6]: a product uses at most six endpoint factors. Addition
    # encodes multiplication without ambiguity on this interval.
    u, v, g = [], [], []
    for j in (0, 2, 4):
        a, b = 32**j, 32**(j+1)
        u.append({-a: 1, -b: 1})
        v.append({a: 1, b: 1})
        g.append({a-b: 1, b-a: 1})
    one = [{0: 1}]*3
    d, s, t = (determinant(cols) for cols in ((one,u,v), (one,g,v), (one,u,g)))
    f = combine((2,multiply(s,t)), (-1,multiply(multiply(u[0],s),d)),
                (-1,multiply(multiply(v[0],t),d)), (1,multiply(g[0],multiply(d,d))))
    result = {}
    for key, value in f.items():
        encoded = key + 8*sum(32**j for j in range(6))
        row = []
        for _ in range(6):
            encoded, digit = divmod(encoded, 32)
            row.append(digit-8)
        assert encoded == 0 and sum(row) == 0 and max(map(abs,row)) <= 6
        result[tuple(row)] = value
    return result


def permutations_of_pairs():
    return [tuple(2*i + (v^b) for i,b in zip(order,flips) for v in (0,1))
            for order in permutations(range(3)) for flips in product(range(2), repeat=3)]


def normalized(v):
    x = [(t-v[-1]) % 13 for t in v]
    unit = next(t for t in x if t)
    return tuple(t*pow(unit,-1,13) % 13 for t in x)


def directions(perms):
    result = set()
    for a,b,c in product(range(13), repeat=3):
        if (a or b or c) != 1:
            continue
        for v in ((0,a,0,b,0,c), (a,b,a,b,c,0)):
            result.add(min(normalized(tuple(v[i] for i in perm)) for perm in perms))
    return sorted(result)


def main():
    poly = coefficients()
    assert len(poly) == 657 and poly[(0,)*6] == -48
    assert max(sum(k*k for k in v) for v in poly) == 10
    perms = permutations_of_pairs()
    assert all(poly[tuple(v[i] for i in perm)] == c
               for v,c in poly.items() for perm in perms)
    rows = set()
    for a,b in combinations(poly,2):
        v = tuple(x-y for x,y in zip(a,b))
        rows.add(min(v,tuple(-i for i in v)))
    assert len(rows) == 6557 and max(sum(k*k for k in v) for v in rows) == 40
    reps = directions(perms)
    assert len(reps) == 82
    with tempfile.TemporaryDirectory() as temp:
        work = Path(temp)
        with (work/'input').open('w') as out:
            for v,c in sorted(poly.items()):
                print(*v,c,file=out)
            for v in sorted(rows):
                print(*v,file=out)
            for v in reps:
                print(*v,file=out)
        source = Path(__file__).with_name('fiber13.cpp').resolve()
        binary = work/'verify'
        subprocess.run(['c++','-std=c++17','-O3',str(source),'-o',str(binary)],check=True)
        with (work/'input').open() as stream:
            subprocess.run([str(binary)],stdin=stream,check=True)


if __name__ == '__main__':
    main()
