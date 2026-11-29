"""Rational upper bound for the density of divisor sums congruent to 2 mod 4."""
from fractions import Fraction

cutoff = 300_000_000
unit = 10**9
total = 0
for a in range(13):
    for t in range(1, 102, 2):
        d = (2**(a + 1) - 1) * t**2
        threshold = cutoff // d
        density = Fraction(1, 4)
        if threshold >= 800:
            exponent = threshold.bit_length() - 1
            lower_log = Fraction(69, 100) * exponent
            analytic = (1 + Fraction(5, 2)/lower_log) / (2*lower_log)
            density = min(density, analytic)
        scaled = unit * density / d
        total += -(-scaled.numerator // scaled.denominator)

tail = Fraction(1, 4) * (Fraction(1, 101) + Fraction(2, 4096))
bound = Fraction(total, unit) + tail
assert bound < Fraction(667, 10_000)
print('finite upper bound in billionths:', total)
print('tail:', tail, 'total upper bound:', bound)
