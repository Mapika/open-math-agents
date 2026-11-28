"""Compare Kurkov's binary recurrence with the Stirling sum using exact integers."""

from math import prod


def dyadic_sums(width, m, k):
    values = [1]
    for index in range(1, 1 << width):
        high = index.bit_length() - 1
        rest = index - (1 << high)
        value = m * (high - index.bit_count() + 2) * values[rest]
        value += k * sum(
            values[rest + (1 << j)] for j in range(high + 1) if not (index >> j) & 1
        )
        values.append(value)
    return [sum(values[:1 << n]) for n in range(width + 1)]


def closed_forms(width, m, k):
    row = [1]
    output = []
    for n in range(1, width + 2):
        row = [0] + [
            row[i - 1] + i * (row[i] if i < len(row) else 0) for i in range(1, n + 1)
        ]
        output.append(sum(
            s * (m - k) ** (n - i) * prod(1 + k * j for j in range(i))
            for i, s in enumerate(row)
        ))
    return output


if __name__ == "__main__":
    for m in range(-3, 4):
        for k in range(-3, 4):
            assert dyadic_sums(11, m, k) == closed_forms(11, m, k), (m, k)
    print("588 identities checked for 0 ≤ n ≤ 11 and −3 ≤ m,k ≤ 3.")
