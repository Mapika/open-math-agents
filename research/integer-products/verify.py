"""Certify the two denominator classifications in proof.md.

Use Python 3.10+ with python-flint. The optional first argument selects the
number of worker processes. FLINT proposes lattice bases. Membership, index
and all lower bounds needed from those bases are verified with exact arithmetic.
"""
from fractions import Fraction
from itertools import product
from math import gcd, isqrt, prod
from multiprocessing import Pool
import sys
from flint import fmpz_mat

PRIMES = (2, 5, 7, 13)
EXPECTED = {(2, 7), (2, 49), (4, 13), (4, 2197), (5, 8)}


def factor(n):
    powers = {}
    for p in range(2, isqrt(n) + 1):
        while n % p == 0:
            powers[p] = powers.get(p, 0) + 1
            n //= p
    if n > 1:
        powers[n] = 1
    return powers


def valuation(n, p):
    result = 0
    while n % p == 0:
        result += 1
        n //= p
    return result


def principal_logs(bases, p, t):
    """Discrete logs after projection to a cyclic group of principal units."""
    s = 2 if p == 2 else 1
    h = 2 if p == 2 else p - 1
    modulus = p**t
    generator = 1 + p**s
    steps = []
    for j in range(t - s):
        g = pow(generator, p**j, modulus)
        place = p**(s + j)
        steps.append((place, pow((g - 1) // place, -1, p), pow(g, -1, modulus)))
    values = []
    for base in bases:
        target = pow(base, h, modulus)
        remainder, value = target, 0
        for j, (place, digit_inverse, inverse_step) in enumerate(steps):
            assert (remainder - 1) % place == 0
            digit = (remainder - 1) // place * digit_inverse % p
            value += digit * p**j
            remainder = remainder * pow(inverse_step, digit, modulus) % modulus
        assert remainder == 1 and pow(generator, value, modulus) == target
        values.append(value)
    order = p**(t - s)
    assert pow(generator, order, modulus) == 1
    assert pow(generator, order // p, modulus) != 1
    return order, values


def excludes_box(logarithms, order, p, bound):
    """All nonzero kernel vectors have norm squared > 1+(dimension-1)*bound²."""
    common = gcd(order, *logarithms)
    index = order // common
    if index == 1:
        return False
    coeffs = [x // common for x in logarithms]
    pivot = next(i for i, x in enumerate(coeffs) if x % p)
    coeffs[pivot], coeffs[-1] = coeffs[-1], coeffs[pivot]
    inverse = pow(coeffs[-1], -1, index)
    dim = len(coeffs)
    rows = []
    for i, c in enumerate(coeffs[:-1]):
        row = [0] * dim
        row[i], row[-1] = 1, (-c * inverse) % index
        rows.append(row)
    rows.append([0] * (dim - 1) + [index])
    reduced = fmpz_mat(rows).lll()
    assert abs(int(reduced.det())) == index
    orthogonal = []
    for row in reduced.tolist():
        original = [int(x) for x in row]
        assert sum(x * y for x, y in zip(original, coeffs)) % index == 0
        vec = [Fraction(x) for x in original]
        for previous, squared in orthogonal:
            ratio = sum(x * y for x, y in zip(vec, previous)) / squared
            vec = [x - ratio * y for x, y in zip(vec, previous)]
        squared = sum(x*x for x in vec)
        if squared <= 1 + (dim - 1) * bound**2:
            return False
        orthogonal.append((vec, squared))
    return True


def trial_precision(p, dim, bound):
    t = 3
    while p**(t - 2) < (2 * dim * bound + 2)**dim:
        t += 1
    return t


def excludes(primes, p, t, bound):
    order, logarithms = principal_logs([-3, *primes], p, t)
    return excludes_box(logarithms, order, p, bound)


def fixed_denominator(a):
    if a % 3 == 0:
        return set(), 0, 0
    left = factor(a)
    right = list(factor(3*a + 1).items())
    primes = [q for q, _ in right]
    p, v = max(left.items(), key=lambda item: item[0]**item[1])
    max_power = max(h for _, h in right)
    bound = 10**45
    while True:
        t = trial_precision(p, len(right) + 1, bound)
        old = bound
        for extra in (1, 4, 12, 24):
            precision = t + extra
            candidate = (precision - 1) * max_power // v
            if candidate >= old:
                break
            if excludes(primes, p, precision, old):
                bound = candidate
                break
        if bound >= old or bound < 4:
            break

    # Split by the first index maximizing the ratio e_i / h_i. With this
    # ratio fixed, the exact acceptance test is one modular congruence.
    solutions, work = set(), 0
    for pivot, (q, h) in enumerate(right):
        for e in range(1, bound + 1):
            caps = [min(bound, (e * hj - int(j < pivot)) // h)
                    for j, (_, hj) in enumerate(right)]
            modulus = prod(pr**((vp*e + h-1)//h) for pr, vp in left.items())
            target = -pow(3 * pow(q, e, modulus), -1, modulus) % modulus
            others = [j for j in range(len(right)) if j != pivot]
            split = (len(others) + 1)//2

            def products(indices):
                for exps in product(*(range(caps[j] + 1) for j in indices)):
                    yield prod(right[j][0]**x for j, x in zip(indices, exps))

            by_residue = {}
            for u in products(others[split:]):
                by_residue.setdefault(u % modulus, []).append(u)
                work += 1
            for w in products(others[:split]):
                work += 1
                for u in by_residue.get(target * pow(w, -1, modulus) % modulus, ()):
                    b = q**e * w * u
                    if b >= a:
                        solutions.add((a, b))
    return solutions, bound, work


def bound_valuation(p, primes, exponent_bound):
    t = trial_precision(p, len(primes) + 1, exponent_bound)
    while not excludes(primes, p, t, exponent_bound):
        t += 3
    return t - 1


def smooth_pair(P, Q):
    left_bound = right_bound = 10**80
    while True:
        U = [bound_valuation(p, Q, right_bound) for p in P]
        V = [bound_valuation(q, P, left_bound) for q in Q]
        new = min(left_bound, max(U)*min(V)), min(right_bound, max(V)*min(U))
        if new == (left_bound, right_bound):
            break
        left_bound, right_bound = new
    threshold = isqrt(max(U)*max(V))

    def enumerate_side(P, Q, U, bound):
        solutions = set()
        for es in product(range(1, min(threshold, bound) + 1), repeat=len(P)):
            a = prod(p**e for p, e in zip(P, es))
            vals = [valuation(3*a + 1, q) for q in Q]
            if not all(vals):
                continue
            caps = [min(w*u//e for u, e in zip(U, es)) for w in vals]
            for fs in product(*(range(1, cap + 1) for cap in caps)):
                b = prod(q**f for q, f in zip(Q, fs))
                other = [valuation(3*b + 1, p) for p in P]
                if all(e*f <= u*v for e, u in zip(es, other) for f, v in zip(fs, vals)):
                    solutions.add(tuple(sorted((a, b))))
        return solutions
    return enumerate_side(P, Q, U, left_bound) | enumerate_side(Q, P, V, right_bound)


if __name__ == '__main__':
    workers = int(sys.argv[1]) if len(sys.argv) > 1 else 1
    found, largest_bound, total_work = set(), 0, 0
    with Pool(workers) as pool:
        for solutions, bound, work in pool.imap(fixed_denominator, range(2, 10001), chunksize=8):
            found.update(solutions)
            largest_bound = max(largest_bound, bound)
            total_work += work
    assert found == EXPECTED
    print('Denominators 2 through 10000:', sorted(found))
    print('Largest final exponent bound:', largest_bound, 'partial products visited:', total_work)
    found, partitions = set(), 0
    for tags in product(range(3), repeat=len(PRIMES)):
        P = tuple(p for p, t in zip(PRIMES, tags) if t == 1)
        Q = tuple(p for p, t in zip(PRIMES, tags) if t == 2)
        if P and Q and P < Q:
            found.update(smooth_pair(P, Q))
            partitions += 1
    assert partitions == 25 and found == EXPECTED
    print('All 25 unordered support patterns:', sorted(found))
