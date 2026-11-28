"""Count both product sets in Goh's question using integer inclusion–exclusion."""
from itertools import combinations
from math import lcm

A = tuple(range(301, 518, 24))
H = 2 * lcm(*A) // 7 - 1


def intersection_sums(h):
    """Row r-1 sums the cardinalities of all r-fold intersections."""
    totals = []
    for size in range(1, len(A) + 1):
        subtotal = 0
        for row in combinations(A, size):
            step = lcm(*row)
            low = (h * A[0] * max(row) + step - 1) // step
            high = h * A[-1] * min(row) // step
            residue = h * pow(step, -1, 24) % 24
            first = low + (residue - low) % 24
            subtotal += max(0, (high - first) // 24 + 1)
        totals.append(subtotal)
    return totals


def union_size(totals):
    return sum(totals[::2]) - sum(totals[1::2])


if __name__ == "__main__":
    # Compare the progression model with directly iterated sumsets for small h.
    sums = {0}
    for h in range(1, 31):
        sums = {a + b for a in A for b in sums}
        direct = {a * s for a in A for s in sums}
        if len(direct) != union_size(intersection_sums(h)):
            raise ArithmeticError(f"small-instance mismatch at {h}")
    before, after = intersection_sums(H), intersection_sums(H + 1)
    counts = tuple(map(union_size, (before, after)))
    if counts != (82576450023294683720152026, 82576450023294683720152019):
        raise ArithmeticError(f"witness mismatch: {counts}")
    print("h =", H)
    print("counts =", counts)
    print("changes by intersection size =", [b - a for a, b in zip(before, after)])
