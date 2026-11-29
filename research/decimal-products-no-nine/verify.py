"""Verify the finite prefix and exhaust the decimal automaton for A381242."""
from collections import deque

MULTIPLIERS = (2, 3, 28, 248, 3272)
PREFIX = (2, 3, 20, 22, 28, 30, 200, 202, 220, 248, 280, 300, 2000, 2002,
          2020, 2022, 2200, 2480, 2800, 3000, 3252, 3272)


def check_prefix():
    terms = []
    for candidate in range(2, 3273):
        new = terms + [candidate]
        # All old triples already passed. Only products with the candidate, or
        # occurrences of the candidate in old products, need to be tested.
        products = [str(candidate * n) for n in new]
        if any(str(n) in product for n in new for product in products):
            continue
        if any(str(candidate) in str(a * b) for a in terms for b in terms):
            continue
        terms.append(candidate)
    assert tuple(terms) == PREFIX
    assert all(m in terms for m in MULTIPLIERS)


def incompatible(u, v):
    return all((u + v + carry) // 10 % 10 in (2, 3) for carry in (0, 1))


def add_window(previous_digit, history, digit):
    window = 10 * digit + previous_digit
    if any(incompatible(window, old) for old in history):
        return None
    return digit, history | {window}


def advance(state, digit):
    carries, previous, history, saw_nine, units = state
    # -1 marks the start, 0..9 stores the first digit, and 10 marks completion
    # of the two checks of the least significant square digits.
    if units == -1:
        if digit == 0 or digit**2 % 10 in (2, 3):
            return None
        units = digit
    elif units < 10:
        if ((10 * digit + units)**2 // 10) % 10 in (2, 3):
            return None
        units = 10
    columns = [m * digit + c for m, c in zip(MULTIPLIERS, carries)]
    if any(col % 10 in (2, 3) for col in columns):
        return None
    extension = add_window(previous, history, columns[0] % 10)
    if extension is None:
        return None
    previous, history = extension
    return tuple(col // 10 for col in columns), previous, history, saw_nine or digit == 9, units


def accepts(state):
    carries, previous, history, saw_nine, _ = state
    if not saw_nine or any(set(str(c)) & {'2', '3'} for c in carries):
        return False
    for digit in (carries[0], 0, 0):
        extension = add_window(previous, history, digit)
        if extension is None:
            return False
        previous, history = extension
    return True


def exhaust():
    initial = ((0,) * len(MULTIPLIERS), 0, frozenset({0}), False, -1)
    seen = {initial}
    todo = deque([initial])
    accepting = 0
    while todo:
        state = todo.popleft()
        for digit in range(10):
            successor = advance(state, digit)
            if successor is None:
                continue
            if digit and accepts(successor):
                accepting += 1
            if successor not in seen:
                seen.add(successor)
                todo.append(successor)
    return len(seen), accepting


if __name__ == '__main__':
    check_prefix()
    result = exhaust()
    print(f'{len(PREFIX)} prefix terms; {result[0]} reachable states; {result[1]} accepting transitions')
    assert result == (6336, 0)
