"""Compare the fixed-depth construction and its individual inputs to direct recurrence evaluation."""
from functools import cache
from math import comb


def binomial(n, j):
    return comb(n, j) if 0 <= j <= n else 0


@cache
def W(n, j):
    if not 0 <= j <= n:
        return b""
    if j == 0:
        return bytes([0])
    if j == n:
        return bytes([1])
    return W(n-1, j) + W(n-1, j-1)


def gaps(word):
    counts = []
    for bit in word:
        if bit:
            counts.append(1)
        else:
            counts[-1] += 1
    return bytes(counts)


def repeated(n):
    return bytes([1])*n


def predicted(d, l):
    blocks = []
    for j in reversed(range(l//d+1)):
        m = l-(d-1)*j
        blocks.append(repeated(sum(binomial(m-s, j) for s in range(1, d))) + W(m, j))
    return b"".join(blocks)


def check(d, depth):
    g = list(range(1, d+1))
    while len(g) <= depth+d+1:
        g.append(g[-1]+g[-d])
    A = [0, 1, 1]
    for n in range(3, g[depth+d]+3):
        u = n-1
        for _ in range(d):
            u = A[u]
        A.append(A[u]+A[n-u])
    diff = bytes([0]+[A[i]-A[i-1] for i in range(1, len(A))])
    T = [0]*(A[-1]+1)
    for n, v in enumerate(A):
        T[v] = n
    freq = [0]+[a-b for a,b in zip(T[1:],T)]

    piece_count = 0
    for l in range(1, depth+1):
        r = l+d-1
        assert T[g[r-1]] == g[r]
        raw = diff[g[r]+1:g[r+1]+1]
        assert raw == predicted(d,l)
        if l <= d:
            assert raw == repeated(l)+bytes([0])
            continue
        k = g[r-1]
        for j in range(l//d, 0, -1):
            m = l-(d-1)*j
            pieces = [W(m-b-1,j) for b in range(d-1)]
            last = W(m-1,j-1)
            streams = [(repeated(sum(map(len,pieces[b+1:]))) + pieces[b] +
                        repeated(len(last)+sum(v.count(1) for v in pieces[:b])))
                       for b in range(d-1)]
            streams.append(repeated(sum(v.count(1) for v in pieces))+last)
            queue = repeated(sum(v.count(0) for v in pieces))+gaps(W(m-1,j))
            seen = [bytearray() for _ in range(d)]
            consumed = []
            for _ in streams[0]:
                k += 1
                u = k
                need = True
                for b in range(d):
                    if need:
                        seen[b].append(diff[u])
                        need = bool(diff[u])
                    u = A[u]
                if not need:
                    consumed.append(freq[k-u])
            assert all(a == b for a,b in zip(streams,seen)), (d,l,j)
            assert queue == bytes(consumed)
            piece_count += 1
        assert k + d-1 == g[r]
    return len(A)-1,piece_count


terms, groups = 0, 0
for d in range(2,17):
    n, z = check(d, min(3*d+8,36))
    terms += n
    groups += z
print(f"Depths 2 through 16; {terms:,} evaluated sequence entries and {groups:,} full multi-stream groups.")
