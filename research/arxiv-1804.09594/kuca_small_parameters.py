"""Certify every even index of Kuca's sequences with starting parameters 5 and 9."""


def cover(n):
    L = n * n + 1
    D = L - n
    offsets = (0, 1, n, L)
    width = 10 * L
    starts = (n * D, n * D + width)
    K = starts[-1] + width
    a = [1]
    for i in range(1, 2 * K + 1):
        a.append(int(sum(a[i - d] for d in offsets[1:] if i >= d) == 1))

    # Three zeros in a reflected edge force the fourth to be zero.
    for start in starts:
        marks = {i for i in range(width) if a[start + i]}
        while True:
            previous = len(marks)
            for j in range(width - L):
                edge = {j + d for d in offsets}
                if len(edge & marks) == 3:
                    marks.update(edge)
            if previous == len(marks):
                break
        if not any(all(i + d in marks for d in range(L)) for i in range(width - L + 1)):
            raise ValueError((n, start, "unsuccessful window"))

    evens = [2, 2 * n, 2 * L]
    for s in range(2 * K):
        x = 2 * n + 2 * s
        pairs = sum(a[i] * a[s - i] for i in range(s // 2 + 1))
        pairs += sum(u + v == x for u in evens for v in evens if u <= v)
        if s > D and pairs < 2:
            raise ValueError((n, s, "fewer than two representations", pairs))
        if (pairs == 1) != (s in (0, D)):
            raise ValueError((n, s, pairs))
    print(f"n={n}: checked s < {2*K} and two disjoint forcing windows for all larger s.")


if __name__ == "__main__":
    for n in (5, 9):
        cover(n)
