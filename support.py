"""Enumerate A219037 terms whose k/2 or k-1 has no prime factor exceeding the bound.

Feed the output of admissible.cpp to this program. All product and congruence
calculations in the support enumeration use Python's unbounded integer arithmetic.
"""
from argparse import ArgumentParser
from collections import defaultdict
from math import lcm, prod
from pathlib import Path


def products(primes):
    values = [1]
    for p in primes:
        values += [v*p for v in values]
    return values


def search(active, opposite, side):
    # For a fixed smooth side, D is the lcm of all its selected order labels.
    possible = {1}
    for order in set(active.values()):
        possible |= {lcm(d, order) for d in possible}
    hits = set()
    tested = 0
    for d in sorted(possible):
        allowed = {p for p, order in active.items() if d % order == 0}
        forced = set()
        for q, other_order in opposite.items():
            if d % q:
                continue
            # q divides the opposite side, hence its order divides our side.
            forced.update(p for p in active if other_order % p == 0)
            # d is the actual lcm. If only one of its possible labels contains
            # q, the prime supplying that label is necessary.
            choices = [p for p in allowed if active[p] % q == 0]
            if len(choices) == 1:
                forced.add(choices[0])
        if not forced <= allowed:
            continue
        fixed = prod(forced)
        free = sorted(allowed - forced)
        split = len(free)//2
        left = defaultdict(list)
        for value in products(free[:split]):
            left[value % d].append(value)
        target = pow(2, -1, d) if side == 'u' else -1
        for right in products(free[split:]):
            residue = target*pow(fixed*right, -1, d) % d
            for value in left.get(residue, ()):
                smooth = fixed*right*value
                if lcm(*(active[p] for p in allowed if smooth % p == 0)) != d:
                    continue
                tested += 1
                u, t = (smooth, 2*smooth-1) if side == 'u' else ((smooth+1)//2, smooth)
                if (pow(2,t,u)+1)%u == 0 and (pow(4,u,t)+1)%t == 0:
                    hits.add(2*u)
    return tested, sorted(hits)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('prime_table',type=Path)
    args = parser.parse_args()
    sides = {'A': {}, 'B': {}}
    for line in args.prime_table.read_text().splitlines():
        side, p, order = line.split()
        sides[side][int(p)] = int(order)
    for name, tag, opp in [('u','A','B'),('t','B','A')]:
        tested, hits = search(sides[tag], sides[opp], name)
        print(name, 'admissible primes', len(sides[tag]), 'exact candidates', tested, 'terms', hits,flush=True)


if __name__ == '__main__':
    main()
