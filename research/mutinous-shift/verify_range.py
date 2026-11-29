from math import isqrt

K = 70_500_000_000_000
witnesses = (5, 11, 17, 23, 37, 59, 89, 101)
for q in witnesses:
    assert q >= 2 and all(q % d for d in range(2, isqrt(q) + 1))
for c in range(4, 100, 2):
    assert any(c < q < 3 * (c // 2 + 1) for q in witnesses)
print(f"Checked 48 even cofactors; K^4 = {K**4}")
