"""Check the finite ranges for the three-summand basis at exponent 31/20."""


def floor_power(j):
    """Return the integer part of j^(31/20) using integer comparisons."""
    value = j**31
    low = 0
    high = 1 << ((value.bit_length() + 19) // 20)
    while high - low > 1:
        middle = (low + high) // 2
        if middle**20 <= value:
            low = middle
        else:
            high = middle
    return high if high**20 <= value else low


def verify():
    low, high = 100_000, 22_100_000
    terms = []
    while (value := floor_power(len(terms))) <= high:
        terms.append(value)

    marked = bytearray(high // 8 + 1)
    for value in terms:
        marked[value // 8] |= 1 << (value % 8)
    singles = int.from_bytes(marked, "little")
    all_targets = (1 << (high + 1)) - 1
    small = (1 << low) - 1
    pair_window = all_targets ^ small
    pairs = 0
    for i, value in enumerate(terms):
        pairs |= (singles << value) & all_targets
        if i % 1000 == 0 and (pairs & pair_window) == pair_window:
            break
    if (pairs & pair_window) != pair_window:
        raise ValueError("Missing a required pair sum")

    small_pairs = pairs & small
    triples = 0
    for value in terms:
        if value >= low:
            break
        triples |= (small_pairs << value) & small
    if triples != small:
        raise ValueError("Missing a required triple sum")
    print(f"Verified {high - low + 1:,} pair targets and {low:,} triple targets.")


if __name__ == "__main__":
    verify()
