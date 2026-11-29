"""Verify every published b-file term against the level recurrence."""
import argparse
import math

def triangular(y):
    return y * (y + 1) // 2

def decomposition(r):
    parts = []
    while r:
        j = (math.isqrt(8 * r + 1) - 1) // 2
        parts.append(j)
        r -= triangular(j)
    return parts

def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('bfile')
    parser.add_argument('--levels', type=int, default=200000)
    args = parser.parse_args()
    with open(args.bfile, encoding='ascii') as f:
        terms = dict(tuple(map(int, x.split())) for x in f if x.strip() and not x.startswith('#'))
    n = r = 0
    f = 1
    hits = []
    for k in range(1, args.levels + 1):
        parts = decomposition(r)
        cost = sum(i * l for i,l in enumerate(parts, 1))
        assert cost + triangular(len(parts)) <= k
        h = (math.isqrt(8 * (k - cost) + 1) - 1) // 2
        r = k - cost - triangular(h)
        if k <= 31:
            print('level, required head budget, residual', k, cost + triangular(len(parts)), r)
        if n < len(terms):
            fk = k * f
            for j in range(1, h + 1):
                length = parts[j - 1] if j <= len(parts) else 0
                for q in range(length + 1):
                    n += 1
                    if n <= len(terms):
                        assert terms[n] == j * fk + q * f, n
            f = fk
        else:
            n += h + sum(parts)
        if not r:
            hits.append((k, n))
    print('Published terms checked', len(terms), 'hits', len(hits), 'last hit', hits[-1])
    print('Published-range hit positions', [n for _, n in hits if n <= len(terms)])
if __name__ == '__main__':
    main()
