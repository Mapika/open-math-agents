"""Compute term n of OEIS A215562 from the seven initial values and recurrence.json."""
import argparse
import json
from pathlib import Path


def polynomial(coefficients, index):
    value = 0
    for coefficient in reversed(coefficients):
        value = value * index + coefficient
    return value


def term(index):
    if index < 0:
        raise ValueError("The index must be nonnegative.")
    window = [1, 7, 403, 40350, 5223915, 783353872, 129141898872]
    if index < len(window):
        return window[index]
    operator = json.loads(Path(__file__).with_name("recurrence.json").read_text())
    for start in range(index - 6):
        coefficients = [polynomial(row, start) for row in operator]
        numerator = -sum(c * a for c, a in zip(coefficients[:-1], window))
        value, remainder = divmod(numerator, coefficients[-1])
        if remainder:
            raise ArithmeticError(f"Nonintegral result at index {start + 7}.")
        window = window[1:] + [value]
    return window[-1]


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("n", type=int)
    args = parser.parse_args()
    if args.n < 0:
        parser.error("n must be nonnegative")
    value = term(args.n)
    import sys
    if hasattr(sys, "set_int_max_str_digits"):
        sys.set_int_max_str_digits(0)
    print(value)
