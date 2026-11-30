"""Emit every lifted parameter and its certified bound on the least orbit element."""

from collections import defaultdict
from math import gcd
import sys


def minimum_bound(parameter, period, odd_count):
    def too_large(x):
        return (3 * x - parameter) ** odd_count > (2 ** period) * x ** odd_count

    lower, upper = parameter, 2 * parameter
    while not too_large(upper):
        upper *= 2
    while upper - lower > 1:
        midpoint = (lower + upper) // 2
        if too_large(midpoint):
            upper = midpoint
        else:
            lower = midpoint
    return lower


def emit_parameters(period_bound):
    signatures = []
    for period in range(2, period_bound + 1):
        for odd_count in range(1, period):
            denominator = 3 ** odd_count - 2 ** period
            if denominator > 0:
                signatures.append((period, odd_count, denominator))

    classes = defaultdict(set)
    for i, (period, odd_count, denominator) in enumerate(signatures):
        for other_period, other_count, other_denominator in signatures[:i]:
            if period * other_count == other_period * odd_count:
                continue
            parameter = gcd(denominator, other_denominator)
            if parameter > 1:
                classes[parameter].update(((period, odd_count), (other_period, other_count)))

    for parameter, signature_set in sorted(classes.items()):
        upper = max(minimum_bound(parameter, *signature) for signature in signature_set)
        print(parameter, upper)


if __name__ == "__main__":
    emit_parameters(int(sys.argv[1]))
