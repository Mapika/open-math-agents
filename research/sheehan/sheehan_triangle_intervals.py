"""Check the parity count, interval reroutings and the five-triangle obstruction."""

from collections import Counter
from itertools import combinations
from math import comb


def matchable_intervals(word):
    intervals = []
    for start in range(len(word)):
        counts = Counter()
        for size in range(1, len(word)):
            counts[word[(start + size - 1) % len(word)]] += 1
            if all(count % 2 == 0 for count in counts.values()):
                intervals.append((start, size))
    return intervals


def cube_count(word):
    full = (1 << len(set(word))) - 1
    visits = Counter()
    parity = 0
    for label in word:
        visits[min(parity, full ^ parity)] += 1
        parity ^= 1 << label
    assert parity == full
    return sum(comb(frequency, 2) for frequency in visits.values())


def words(triangles):
    """List words up to label permutations, retaining a distinguished first gap."""
    def extend(word, remaining, used):
        if len(word) == 3 * triangles:
            if word[0] != word[-1]:
                yield tuple(word)
            return
        for label in range(min(used + 1, triangles)):
            if remaining[label] and (not word or label != word[-1]):
                remaining[label] -= 1
                word.append(label)
                yield from extend(word, remaining, max(used, label + 1))
                word.pop()
                remaining[label] += 1

    yield from extend([], [3] * triangles, 0)


def path_count(labels):
    neighbors = [set() for _ in labels]
    for left, right in combinations(range(len(labels)), 2):
        if right == left + 1 or labels[left] == labels[right]:
            neighbors[left].add(right)
            neighbors[right].add(left)
    target = len(labels) - 1

    def visit(last, seen):
        if last == target:
            return int(len(seen) == len(labels))
        return sum(visit(v, seen | {v}) for v in neighbors[last] - seen)

    return visit(0, {0})


def main():
    verified_paths = set()
    for triangles in (2, 3, 4):
        total = 0
        minimum = 3 * triangles * (3 * triangles - 1) // 2
        for word in words(triangles):
            intervals = matchable_intervals(word)
            assert len(intervals) == cube_count(word)
            minimum = min(minimum, len(intervals))
            for start, length in intervals:
                labels = (word * 2)[start:start + length]
                names = {label: i for i, label in enumerate(dict.fromkeys(labels))}
                shape = tuple(names[label] for label in labels)
                if shape not in verified_paths:
                    number = path_count(shape)
                    assert number >= 2 and number % 2 == 0
                    verified_paths.add(shape)
            total += 1
        assert minimum == {2: 6, 3: 6, 4: 4}[triangles]
        print(triangles, total, minimum)
    word = (0, 1, 0, 2, 1, 3, 1, 2, 4, 3, 2, 0, 4, 3, 4)
    for triangles in range(5, 41):
        assert set(Counter(word).values()) == {3}
        assert all(word[i-1] != v for i, v in enumerate(word))
        assert cube_count(word) == 0 and not matchable_intervals(word)
        word = (word[0], triangles, word[1], triangles, word[2], triangles, *word[3:])


if __name__ == "__main__":
    main()
