"""Verify the decimal block certificate and the index-eight transition."""
from collections import Counter

coefficient = 21881188
block = 8801002090999900009097998911
multiplier = 402217744804345175824

assert 9 * coefficient == 196930692
assert block + 1 == multiplier * coefficient
assert 1 < multiplier < 10**28 + 1
for word in (str(coefficient - 1), str(block)):
    assert all(int(x) + int(y) == 9 for x, y in zip(word, reversed(word)))
assert Counter(str(block)) == Counter(str(coefficient - 1)) + Counter("09" * 10)

def predicted(k):
    return coefficient * (10**k - 1)

previous = predicted(32)
candidate = multiplier * previous
assert str(previous) == "2188118799999999999999999999999978118812"
assert str(candidate) == "880100209099990000909799891199991198997909000099990902001088"
assert previous < candidate < predicted(64)
assert str(candidate) == str(candidate)[::-1]
assert Counter(str(candidate)) == Counter(str(previous)) + Counter("0" * 20)
print("Exact witness verified.")
