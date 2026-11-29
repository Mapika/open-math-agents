"""Independent small-alphabet dynamic program for the four-letter word count."""
from functools import cache
from math import comb


def count_words(n):
    @cache
    def count(remaining, previous):
        if not any(remaining):
            return 1
        total = 0
        for letter, amount in enumerate(remaining):
            if amount and (previous is None or abs(letter - previous) <= 1):
                after = list(remaining)
                after[letter] -= 1
                total += count(tuple(after), letter)
        return total

    return count((n,) * 4, None)


def bala(n):
    return sum(comb(n, j) ** 2 * comb(max(n + j - 1, 0), j) ** 2
               for j in range(n + 1))


if __name__ == "__main__":
    for n in range(11):
        count = count_words(n)
        assert count == bala(n), (n, count, bala(n))
        print(n, count)
