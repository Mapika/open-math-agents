"""Exact fixed-prefix and symbolic leading-sign checks. Requires python-flint."""
from math import comb
from flint import fmpz_poly as Poly

X = Poly([0, 1])
E = (2, 4, 18)
# Coefficients of the proposed generating function in Z[a].
c = []
for n in range(102):
    f = X if n == 0 else int(n == 1) - int(n in E)
    cn = f + sum((factor * c[n-lag]
                  for lag, factor in [(1,X-1),(2,1),(3,-1),(5,-1),(19,-1)]
                  if n >= lag), Poly())
    c.append(cn)
    if n >= 2:
        rem = c[n-1]**2 - c[n-2]*cn
        assert rem == 0 or rem.leading_coefficient() > 0
        assert (c[n-2]-rem).leading_coefficient() > 0

def reciprocal(f, order):
    assert f[0] == 1
    v = [1]
    for j in range(1,order+1):
        v.append(-sum(v[j-i]*f[i] for i in range(1,j+1)))
    return Poly(v)

# t = 1/(a-1), Q = t*q. All polynomials below truncate exact power series.
limit = 5
Q = Poly([1])
for _ in range(limit+1):
    v = reciprocal(Q, limit)
    Q = (1 + X**2*v - sum((X**(e+1)*v**e for e in E),Poly())).truncate(limit+1)
R = 1 + X**14 + X**16 - X**17 + X**19
def leading_layer(m, r, h):
    # Coefficient of t^(m-1+h) in the centered difference with output 18m+r.
    out = 0
    for i in range(h+1):
        deficit = 18*i+1-r
        if deficit < 0:
            continue
        rpow = (R**(m+i)).truncate(deficit+1)
        for b, qpart in enumerate((Q**2,-2*X*Q,X**2)):
            d = deficit-b
            if d >= 0:
                out += qpart[h-i] * (rpow[d] + (rpow[d-1] if d else 0))
    return int(out)

for r in range(18):
    for h in range(limit+1):
        # The degree in m is at most floor((18h+1-r)/14) by binomial expansion.
        degree = max(0,(18*h+1-r)//14)
        values = [leading_layer(5+i,r,h) for i in range(degree+1)]
        coefficients = []
        while values:
            coefficients.append(values[0])
            values = [b-a for a,b in zip(values,values[1:])]
        if any(coefficients):
            assert coefficients[0] > 0 and min(coefficients) >= 0
            print('r',r,'layer',h,'Newton coefficients from m=5',coefficients)
            break
    else:
        raise AssertionError(r)
