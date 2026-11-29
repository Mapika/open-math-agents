"""Verify the binary supports used in the proof using exact integers."""
A = 524289
B = 275414254593

def support(n):
    return [j for j in range(n.bit_length()) if n & (1 << j)]

assert A + (B << 41) == 605642350760526229274625
for value, bits in [
    (A, [0, 19]),
    (B, [0, 10, *range(19, 29), 38]),
    (A**2, [0, 20, 38]),
    (2*A*B, [1, 11, 31, 49, 58]),
    (B**2, [0, 11, 38, 39, 40, 68, 76]),
]:
    assert support(value) == bits
assert A < 2**59 and A**2 < 2**59 and 2*A*B < 2**59
print("Verified the five binary supports and the uniform width bound.")
assert ((A + (B << 58))**2).bit_count() == 14
