"""Check the emitted histogram and the strict contraction using rational arithmetic."""
from fractions import Fraction as F
from pathlib import Path
import sys

with Path(sys.argv[1]).open() as source:
    counts = [int(line) for line in source]
assert len(counts) == 37 and all(c >= 0 for c in counts)
den = 10**8
a0, a1 = F(57919506, den), F(57919507, den)
b0, b1 = F(42081022, den), F(42081023, den)
assert a0**33 * 2**26 < 1 < a1**33 * 2**26
assert b0**33 * 3**26 < 1 < b1**33 * 3**26
assert a0 + b0 > 1
upper = a1*b1 + b1**3*sum(c*a1**j*b1**(36-j) for j,c in enumerate(counts))
assert F(41,10)*upper < 1
print(f"{sum(counts)} accepted words. Strict contraction at 41/10.")
