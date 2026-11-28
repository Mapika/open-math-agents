# Positive high-degree coefficients for all generalized snake order polytopes

For a generalized snake word of length n−1, with n ≥ 1, the order polytope has dimension d=2n+2. Its Ehrhart polynomial has a strictly positive coefficient of every degree m ≤ d satisfying
$$
m\ \ge\ n\log(5+4/n).
$$
This proves positivity for a range comprising asymptotically 19.53% of the coefficients, uniformly over all snake words. The regular-snake case gives the same range in Wang's signed Stirling–Delannoy question. The sign of the remaining coefficients requires other information. [Wang's question](https://mathoverflow.net/questions/470929) · [Lee, Vindas-Meléndez and Wang, Conjecture 5.2 and Theorem 4.8](https://doi.org/10.1016/j.disc.2026.115072)

## A bound for every symmetric numerator

Let h₀,…,hₙ be nonnegative reals with hᵢ=hₙ₋ᵢ and positive sum. Define
$$
E(x)=\sum_{i=0}^n h_i\binom{x+d-i}{d},
\qquad
p(x)=\prod_{k=1}^d(x+k-n/2).
$$
Then d! E(x) is the sum of hᵢ p(x+n/2−i). In its Taylor expansion around x all odd-order derivatives of p cancel by symmetry. Every even-order derivative has a nonnegative multiplier, and the multiplier of p itself is strictly positive.

It suffices to place all the roots of the mth derivative of p strictly below zero. Indeed, that derivative then has strictly positive coefficients since its leading coefficient is positive. In particular, every higher derivative through order d has positive value at zero. Taylor expansion of d! E at order m yields
$$
d! E^{(m)}(0)=
\sum_{\ell=0}^{d-m}\frac{p^{(m+\ell)}(0)}{\ell!}
\sum_{i=0}^n h_i(n/2-i)^\ell >0.
$$
The odd moments vanish and the term at ℓ=0 is positive. At m=d the assertion follows directly from the leading coefficient.

For m<d use the derivative root bound attributed to Marcus and proved by Ravichandran. For a real-rooted p, any b above its largest root, and logarithmic derivative Φ(b)=Σₖ1/(b−λₖ), the largest root of its mth derivative is at most b−m/Φ(b). This version for general b follows also by translating the roots in Theorem 1.4. [Ravichandran, Theorem 1.4 and Proposition 3.2](https://arxiv.org/abs/1609.04187)

Here λₖ=n/2−k and we take b=n. Since the summand is strictly decreasing, comparison with the integral gives
$$
\Phi(n)=\sum_{k=1}^{2n+2}\frac1{n/2+k}
<\int_0^{2n+2}\frac{dt}{n/2+t}
=\log(5+4/n).
$$
Hence m≥n log(5+4/n) implies b−m/Φ(b)<0 as required. The exact finite sufficient condition is m>n Φ(n).

For generalized snakes, the Ehrhart numerator has nonnegative coefficients and is palindromic. Its degree is n. Indeed the graded poset has 2n+2 elements and rank n+1, so strict interior labelings of its order polytope first occur at dilation n+3. A maximal chain forces this lower bound and the rank labeling shifted by one attains it. Ehrhart reciprocity gives numerator degree d+1−(n+3)=n. The regular snake has hᵢ=D(n−i,i) by Theorem 4.8 of Lee, Vindas-Meléndez and Wang. Multiplying E by (d−1)! yields exactly Wang's polynomial. The fraction of degrees proved positive tends to 1−(log 5)/2.
