"""Check the recolouring bound and the two-edge cut example by enumeration."""
from collections import Counter
from itertools import combinations
from math import perm


def colourings(edges, k):
    """Yield the proper labelled colourings in edge order."""
    used = [set() for _ in range(1 + max((v for edge in edges for v in edge), default=-1))]
    colours = []

    def extend(i):
        if i == len(edges):
            yield tuple(colours)
            return
        u, v = edges[i]
        for colour in range(k):
            if colour in used[u] or colour in used[v]:
                continue
            used[u].add(colour)
            used[v].add(colour)
            colours.append(colour)
            yield from extend(i + 1)
            colours.pop()
            used[u].remove(colour)
            used[v].remove(colour)

    yield from extend(0)


def subsets(items):
    for length in range(len(items) + 1):
        yield from combinations(items, length)


def check_small_graphs():
    cases = 0
    for edges in subsets(tuple(combinations(range(4), 2))):
        centre = max(range(4), key=lambda u: sum(u in e for e in edges))
        for k in range(1, 6):
            colour_list = list(colourings(edges, k))
            for fixed in subsets(range(len(edges))):
                r = sum(centre in edges[i] for i in fixed)
                extensions = Counter(tuple(f[i] for i in fixed) for f in colour_list)
                if not extensions:
                    continue
                # Use the largest adjacent-edge count among the fixed nonstar edges.
                off_star = [set(edges[i]) for i in fixed if centre not in edges[i]]
                degree = max((sum(bool(edge.intersection(other)) for other in edges) - 1
                              for edge in off_star), default=0)
                multiplier = perm(k, r) * max(1, k - degree) ** (len(fixed) - r)
                assert len(colour_list) >= multiplier * max(extensions.values())
                if 7 * k >= 6 * len(edges):
                    assert 9**len(fixed) * len(colour_list) >= (
                        (2*k)**len(fixed) * max(extensions.values()))
                cases += len(extensions)
    return cases


def check_cut(k):
    # Join two complete bipartite blocks by exchanging the edges (0, k).
    block = [(x, k + y) for x in range(k) for y in range(k) if (x, y) != (0, 0)]
    edges = block + [(u + 2*k, v + 2*k) for u, v in block] + [(0, 3*k), (2*k, k)]
    pairs = Counter((f[-2], f[-1]) for f in colourings(edges, k))
    assert set(pairs) == {(i, i) for i in range(k)}
    assert sum(pairs.values()) == k * pairs[0, 0]
    return sum(pairs.values()), pairs[0, 0]


if __name__ == "__main__":
    print("Extendible prescriptions checked on labelled four-vertex graphs:", check_small_graphs())
    for palette in (2, 3):
        print(f"Two-block example, k={palette}, (all, prescribed) =", check_cut(palette))
