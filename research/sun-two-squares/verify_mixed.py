"""Verify the decimal counterexample to all six mixed Sun representations.

Run with Python 3.9+ and NumPy. Only exact integer arithmetic is used.
"""
import hashlib
import json
import math
import sys
from pathlib import Path

import numpy as np


def require(condition, message):
    if not condition:
        raise ValueError(message)


def is_prime(n):
    return n >= 2 and all(n % d for d in range(2, math.isqrt(n) + 1))


def load_witness(directory):
    digits = (directory / "counterexample.txt").read_text().strip()
    require(len(digits) == 10099 and digits.isascii() and digits.isdigit(), "decimal format")
    digest = hashlib.sha256(digits.encode("ascii")).hexdigest()
    require(digest == "084d583dce52933f0bbfa81fd533679f394a5c70740b40fcceea362c0daec147", "decimal hash")
    if hasattr(sys, "set_int_max_str_digits"):
        sys.set_int_max_str_digits(10100)
    n = int(digits)
    records = json.loads((directory / "congruences.json").read_text())
    binary_residue, binary_modulus = records[0]
    require(binary_modulus == 65536 and n % binary_modulus == binary_residue, "binary residue")
    require(n % 4 == 3, "initial obstruction")
    used = set()
    for residue, modulus in records[1:]:
        p = math.isqrt(modulus)
        require(p*p == modulus and p % 4 == 3 and is_prime(p), "odd prime square")
        require(p not in used and n % modulus == residue, "repeated prime or incorrect residue")
        used.add(p)
    return n, records


def shift_values(n):
    values = set()
    central = 1
    j = 0
    while True:
        catalan, remainder = divmod(central, j+1)
        require(remainder == 0, "Catalan division")
        if catalan > n:
            break
        for shift in (catalan, central, (2*j+1)*catalan):
            if shift <= n:
                values.add(shift)
        central, remainder = divmod((4*j+2)*central, j+1)
        require(remainder == 0, "central-binomial division")
        j += 1
    return sorted(values), j-1


def verify(directory):
    n, records = load_witness(directory)
    values, last = shift_values(n)
    residue, modulus = records[0]
    binary = np.array([v % modulus for v in values], dtype=np.int32)
    reject = np.zeros(modulus, dtype=bool)
    for r in range(1, modulus):
        low_bit = r & -r
        reject[r] = 4*low_bit <= modulus and (r//low_bit) % 4 == 3

    # If neither value is exceptional, n-u-v is 3 modulo 4. The filter
    # below visits the remaining unordered pairs exactly once. It even
    # includes pairs whose sum exceeds n, which are harmless.
    exceptional = binary % 4 != 0
    indices = np.arange(len(values), dtype=np.int32)
    left, right = [], []
    for i in np.flatnonzero(exceptional):
        keep = (~exceptional | (indices >= i)) & ~reject[(residue-binary[i]-binary) % modulus]
        js = indices[keep]
        left.append(np.full(len(js), i, dtype=np.int32))
        right.append(js)
    left, right = np.concatenate(left), np.concatenate(right)
    initial = len(left)
    for residue, modulus in records[1:]:
        if not len(left):
            break
        # Reduce the actual big integers. The discovery algorithm used
        # multiplicative recurrences for residues instead.
        active = np.union1d(left, right)
        reduced = np.empty(len(values), dtype=np.int64)
        reduced[active] = [values[i] % modulus for i in active]
        rem = (residue - reduced[left] - reduced[right]) % modulus
        p = math.isqrt(modulus)
        keep = (rem == 0) | (rem % p != 0)
        left, right = left[keep], right[keep]
    require(len(left) == 0, "uncovered pair")
    print(f"Verified {len(values):,} distinct shifts through Catalan index {last:,}.")
    print(f"All {len(values)*(len(values)+1)//2:,} unordered pairs excluded.")
    print(f"{initial:,} pairs passed the binary test and were excluded by odd primes.")


if __name__ == "__main__":
    verify(Path(__file__).resolve().parent)
