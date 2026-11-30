# How often the large-prime criterion applies

Let C be the rational sequence in Granvik's conjecture. The set of indices n>2 for which the large-prime theorem proves C(n)≠n has lower natural density at least log 2, approximately 69.31%.

For integer X, count integers m≤X that have a prime divisor p>√X and that are composite. Distinct such primes cannot divide the same m. For each p there are exactly ⌊X/p⌋−1 composite multiples. The total divided by X is therefore
$$
\sum_{\sqrt X<p\le X}\frac1p + O\!\left(\frac{\pi(X)}X\right)=\log 2+o(1).
$$
Here the last equality is Mertens' theorem for the sum of reciprocals of primes, and π(X)=o(X). Equivalently one can use the classical count of integers with no prime factor larger than √X.

Set n=m−1. Then n+1=m is composite and p²>X≥n+1, so the [large-prime theorem](large-prime.md) applies at every resulting n>2. Distinct m give distinct n, and all these indices are below X. Taking the lower limit proves the bound. The other neighbor can certify more indices. The joint distribution of the two neighbors plays no role.

[Granvik's conjecture](https://oeis.org/A277439) · [Granville's account of the classical smooth-number count](https://dms.umontreal.ca/~andrew/PDF/BookChaps1n2.pdf)
