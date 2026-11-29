"""Exact initial coefficients and sign indices of exp(tanh(z)^2)."""
from math import comb


def coefficients(nmax):
    # T[r] is the (2r+1)st derivative of tanh at zero.
    tangent = [1]
    values = [1]
    for n in range(1, nmax + 1):
        tn = -sum(comb(2 * n, 2 * i + 1) * tangent[i] * tangent[n - 1 - i]
                  for i in range(n))
        tangent.append(tn)
        # (exp g)' = g' exp g, and g = tanh^2 = 1 - tanh'.
        values.append(-sum(comb(2 * n - 1, 2 * j - 1) * tangent[j] * values[n - j]
                           for j in range(1, n + 1)))
    return values


if __name__ == "__main__":
    a = coefficients(160)
    assert all(v % (1 << (n + 1)) == 1 << n for n, v in enumerate(a))
    observed = [i for i in range(len(a) - 1) if a[i] * a[i + 1] > 0]
    expected = [0, 2, 6, 10, 16, 22, 29, 37, 45, 54, 63, 73, 83, 93,
                104, 116, 128, 140, 153]
    assert observed == expected
    print("Verified exact valuations through n=160 and the first 19 sign indices.")
