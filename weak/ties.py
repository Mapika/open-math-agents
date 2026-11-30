"""Verify the common prefix of all admissible upper roundings by integer division."""
from hashlib import sha256

a, b = 3, 8
for n in range(6000):
    quotient, remainder = divmod(b * b, a)
    assert 0 < remainder < a, n
    a, b = b, quotient + 1
for n, value in ((6000, a), (6001, b)):
    raw = value.to_bytes((value.bit_length() + 7) // 8, "big")
    print(n, value.bit_length(), sha256(raw).hexdigest())
