"""Exact finite cross-check of the Motzkin cap argument, using bitsets."""

from math import isqrt


def check(last: int = 23) -> None:
    # Integer-square-root rounding directly implements the source recurrence.
    u = [0, 1]
    for i in range(1, last + 1):
        depth = (1 + isqrt(8 * i)) // 2
        u.append(2 * u[i] - u[i - depth])
    weights = [0] + [v - t for t, v in zip(u, u[1:])]
    caps = [0]
    full = [1]
    bounded = [1]
    for i in range(1, last):
        caps.append(caps[-1] + (i > caps[-1] * (caps[-1] + 1) // 2))
        for states, cap in ((full, i), (bounded, caps[i])):
            old = states[:]
            states.clear()
            for h in range(cap + 1):
                hits = 0
                for v in old[max(0, h - 1) : h + 2]:
                    hits |= v
                states.append(hits << (h * weights[i]))

        for h, hits in enumerate(bounded):
            lower = sum(max(h + j - i, 0) * weights[j] for j in range(1, i + 1))
            upper = sum(min(caps[j], h + i - j) * weights[j] for j in range(1, i + 1))
            if hits.bit_length() != upper + 1 or (hits >> lower).bit_count() != upper - lower + 1 or (hits & -hits).bit_length() != lower + 1:
                raise ValueError(f"interval mismatch at level {i}, endpoint {h}")
        gap = (full[0] + 1) & ~full[0]
        if gap.bit_length() - 1 != weights[i + 1]:
            raise ValueError(f"uncapped mex mismatch at stage {i + 1}")
    print(f"All endpoint intervals and uncapped sequence terms through stage {last} agree.")


if __name__ == "__main__":
    check()
