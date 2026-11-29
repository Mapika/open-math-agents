"""Check the seven strict comparisons and the precise minimum top they force."""
from itertools import combinations_with_replacement


WITNESS = (318, 186, 148, 127, 122, 118, 115, 109)
CORE = ((5, 5, 4, 6), (2, 2, 1, 5), (4, 4, 3, 5), (3, 3, 2, 7),
        (1, 1, 0, 7), (6, 6, 4, 7), (3, 7, 5, 5))


def least_extremal_top(h):
    v = h
    for _ in range(7):
        v = v*v // h + 1
    return v


def verify():
    products = (WITNESS[i]*WITNESS[j] for i, j in
                combinations_with_replacement(range(8), 2))
    assert len(set(products)) == 36
    assert all(WITNESS[i] > WITNESS[i+1] for i in range(7))
    assert all(WITNESS[i]*WITNESS[j] < WITNESS[k]*WITNESS[l] for i,j,k,l in CORE)
    assert min(least_extremal_top(h) for h in range(1, 308)) == 307

    target = WITNESS[0]
    for h in range(1, target):
        for g in range(h+1, target):
            for f in range(g+1, target):
                e = 1 + max(g*g // h, f*f // g)
                d = 1 + e*e // f
                if d*h >= f*f:
                    continue
                c = 1 + d*d // h
                b = 1 + c*c // f
                a = 1 + b*b // h
                assert a >= target
    print("36 distinct products, extremal maximum 307, least top for the counterexample 318")


if __name__ == "__main__":
    verify()
