"""Certified enclosure of the common squarefree multiplier mean. Requires python-flint."""
from array import array
from math import isqrt, prod

from flint import arb, ctx

ctx.prec = 768
J = 20
M = 32
small_primes = [p for p in range(2, J + 1) if all(p % i for i in range(2, isqrt(p) + 1))]
den = prod(p*p for p in small_primes)
assert den < 2**64
weights = array("Q", [1]) * (1 << J)
for p in small_primes:
    modulus = p*p
    # Distinct unit classes among the selected multipliers. Inversion permutes them.
    tags = [1 << ((i+1) % modulus) if (i+1) % p else 0 for i in range(J)]
    # Coordinate compression keeps each mask within a 32-bit unsigned integer.
    codes = {tag: 1 << j for j, tag in enumerate(sorted(set(tags) - {0}))}
    seen = array("I", [0]) * len(weights)
    for i, tag in enumerate(tags):
        block = 1 << i
        marker = codes.get(tag, 0)
        for lower in range(block):
            mask = block + lower
            seen[mask] = seen[lower] | marker
    for mask, hits in enumerate(seen):
        weights[mask] *= modulus - hits.bit_count()

# Group exact inclusion-exclusion coefficients by prefix endpoint and subset size.
by_length = [[0]*(J+1) for _ in range(J+1)]
for mask, weight in enumerate(weights):
    size = mask.bit_count()
    by_length[mask.bit_length()][size] += (-1)**size * weight

# Z_m is the zeta Euler product restricted to primes above J.
log_z = [None]
for m in range(1, M+1):
    z = arb(2*m).zeta()
    for p in small_primes:
        z *= 1 - arb(1) / arb(p)**(2*m)
    log_z.append(z.log())

tails = []
for size in range(J+1):
    # Necklace numbers a_m from s^m = sum_{d|m} d*a_d.
    necklace = [0]
    log_product = arb(0)
    for m in range(1, M+1):
        numer = size**m - sum(d*necklace[d] for d in range(1, m) if m % d == 0)
        assert numer % m == 0 and numer >= 0
        necklace.append(numer//m)
        log_product -= necklace[m] * log_z[m]
    ratio = arb(size) / (J*J)
    # For p>J, -log(1-p^(-2m)) <= 2*p^(-2m). Integrate x^(-2m) from J.
    err = 2*J*ratio**(M+1)/(1-ratio)
    tails.append((log_product + arb(0, err.upper())).exp())

rho = arb(0)
partial = arb(0)
for endpoint in range(J+1):
    rho += sum(w * t for w, t in zip(by_length[endpoint], tails)) / den
    partial += rho
print("last failure probability", rho)
# For j=J+1,...,114, use monotonicity. From j=115 onward, use the common-mean
# proof's factorial bound, summing only odd integers above floor(sqrt(j)).
# Sum over odd m>=11 of 1/m² < sum 1/((m-1)(m+1)) = 1/20.
# Hence e*mu/t < 0.35, yielding the following five-index blocks.
r = arb(35)/100
tail115 = 5*r**46/(1-r*r)
print("partial expectation", partial)
upper = partial + (114-J)*rho + tail115
print("bounds", partial.lower(), upper.upper())

scale = 10**18
assert partial * scale > 1469481887614294654
assert upper * scale < 1469481887614294659
assert partial * (10**19) > 14694818876142946549
assert upper * (10**19) < 14694818876142946554
