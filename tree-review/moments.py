"""Independent Schur/Herglotz moment certificate for Boyd's S(3,8) gap."""
from collections import Counter
from flint import arb, ctx

ctx.prec = 1400
scale = 2 ** 1250
a, b = 3, 8
for _ in range(6000):
    a, b = b, 1 + divmod(b * b, a)[0]
left = a * scale // (b + 1)
right = -((-a * scale) // b)
p = arb(left).union(arb(right)) / scale
assert 3 < p + 1/p < 4
print("Enclosing dyadic grid width", right - left, "units of 2^-1250")
print("Approximate interval reciprocal", (1/p).str(20))

def ceil_lower(x):
    return int(x.lower().ceil().unique_fmpz())

def floor_upper(x):
    return int(x.upper().floor().unique_fmpz())

def dot_reverse(x, y):
    return sum((u * v for u, v in zip(x, reversed(y))), arb(0))

count = Counter({0: 1})

def extend(last_f, g, moments, predictor, variance, m0):
    # g holds g0 through g_(n-1), moments holds c1 through c_(n-1)
    n = len(g)
    count[n] += 1
    assert n < 128 and variance > 0
    predicted = dot_reverse(predictor, moments)
    # g_n = p f_n + p g_(n-1) - f_(n-1).
    # At n>=1, c_n = [z^n] (1-g)^-1 = intercept + slope * f_n.
    base = p * g[-1] - last_f
    intercept = m0 * (m0 * base + dot_reverse(g[1:], moments))
    slope = m0*m0*p
    lower = ceil_lower((predicted - variance - intercept) / slope)
    upper = floor_upper((predicted + variance - intercept) / slope)
    for k in range(lower, upper + 1):
        if n == 1 and last_f == 1 and k == 0:
            continue
        next_c = intercept + slope*k
        reflection = (next_c - predicted)/variance
        if abs(reflection) > 1:
            continue
        assert abs(reflection) < 1, (n, k, reflection.str(16))
        weights = [x-reflection*y for x,y in zip(predictor,reversed(predictor))]
        extend(k, g+[p*k + base], moments+[next_c], weights+[reflection],
               variance*(1-reflection*reflection), m0)

# Positive f(0) may take every value through 1/p, including an endpoint.
for f0 in range(1, floor_upper(1/p)+1):
    g0 = p * f0
    assert 0 < g0 < 1
    m0 = 1/(1-g0)
    extend(f0, [g0], [], [], (1+g0)*m0, m0)

print(sorted(count.items()))
print("Nonempty prefixes", sum(count.values()), "longest", max(count))
