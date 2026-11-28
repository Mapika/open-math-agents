"""Verify the signed path identities and the smallest odd optimal schedules."""
from collections import Counter
from itertools import combinations


def chord_paths(n, a):
    adjacency = [{(v-1) % n, (v+1) % n} for v in range(n)]
    adjacency[0].add(a)
    adjacency[a].add(0)
    count = 0

    def extend(v, used, sign, crossing):
        nonlocal count
        if used.bit_count() == n:
            if crossing:
                assert sign == crossing*(n-2*a)
            else:
                assert abs(sign) == n-1
            count += 1
            return
        for w in adjacency[v]:
            if used & (1 << w):
                continue
            if (v,w) in ((0,a),(a,0)):
                assert not crossing
                extend(w, used | (1 << w), sign, 1 if v == 0 else -1)
            else:
                extend(w, used | (1 << w), sign + (1 if (w-v) % n == 1 else -1), crossing)
    for v in range(n):
        extend(v,1 << v,0,0)
    return count


def five():
    tally = Counter()
    def extend(occupants, visits, boxes, tokens, length):
        if length == 10:
            tally[len(boxes), len(tokens)] += 1
            return
        for a,b in combinations(range(5),2):
            i,j = occupants[a],occupants[b]
            if visits[i] & (1 << b) or visits[j] & (1 << a):
                continue
            following = occupants[:]
            following[a],following[b] = j,i
            seen = visits[:]
            seen[i] |= 1 << b
            seen[j] |= 1 << a
            extend(following, seen, boxes | {(a,b)}, tokens | {tuple(sorted((i,j)))}, length+1)
    extend(list(range(5)),[1 << i for i in range(5)],set(),set(),0)
    assert tally == Counter({(8,8):240})
    return tally


if __name__ == '__main__':
    paths = sum(chord_paths(n,a) for n in range(5,32,2) for a in range(2,n-1))
    print(f'{paths} directed Hamiltonian paths checked through order 31; five-box schedules {five()}.')
