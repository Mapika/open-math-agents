"""Check Heinz and Kotěšovec's b-file and the first four periodic coefficients."""
from argparse import ArgumentParser
from collections import Counter
from fractions import Fraction
from math import comb, factorial, prod


def allowed_count(limit, lengths, facts):
    values = [1]
    for k in range(1, limit + 1):
        values.append(sum(facts[k - 1] // facts[k - d] * values[k - d]
                          for d in lengths if d <= k))
    return values


def fixed_half(n, facts):
    good = [d for d in range(1, 2 * n + 1) if n % d == 0]
    bad = [d for d in range(1, n + 1) if n % d != 0]
    on_complement = allowed_count(2 * n, good, facts)
    on_support = allowed_count(n, bad, facts)
    return sum(comb(n, b) * on_support[b] * on_complement[2 * n - b]
               for b in range(n + 1))


def partitions(slots, left=Fraction(2), minimum=1):
    if slots == 0:
        if left == 0:
            yield ()
        return
    if left <= 0:
        return
    lo = max(minimum, (left.denominator + left.numerator - 1) // left.numerator)
    hi = slots * left.denominator // left.numerator
    for q in range(lo, hi + 1):
        for rest in partitions(slots - 1, left - Fraction(1, q), q):
            yield (q, *rest)


def coefficient(n, r):
    return sum(Fraction(prod(qs), prod(factorial(m) for m in Counter(qs).values()))
               for qs in partitions(r) if all(n % q == 0 for q in qs))


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('bfile', help='https://oeis.org/A246073/b246073.txt')
    args = parser.parse_args()
    with open(args.bfile, encoding='utf-8') as file:
        rows = [tuple(map(int, line.split())) for line in file
                if line.strip() and not line.lstrip().startswith('#')]
    facts = [factorial(k) for k in range(2 * max(n for n, _ in rows) + 1)]
    for n, value in rows:
        assert fixed_half(n, facts) == value, n
        assert coefficient(n, 2) == Fraction(1, 2)
        assert coefficient(n, 3) == 2 * (n % 2 == 0)
        assert coefficient(n, 4) == (Fraction(2, 3) * (n % 2 == 0)
                                    + Fraction(9, 2) * (n % 3 == 0)
                                    + 16 * (n % 4 == 0) + 36 * (n % 6 == 0))
    print(f"All {len(rows)} b-file terms and periodic coefficient checks passed.")


if __name__ == '__main__':
    main()
