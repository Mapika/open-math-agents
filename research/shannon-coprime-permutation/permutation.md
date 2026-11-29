# The divisor-count coprimality sequence is a permutation

Scott R. Shannon defined a(1)=1 and a(2)=2. Each later term is the least unused positive integer m coprime to the preceding τ(m) terms, or to all preceding terms if fewer exist. We prove Shannon’s 2022 conjecture that every positive integer occurs. In fact, for every fixed prime p, the indices at which p divides a(n) have natural density zero. [OEIS A356903](https://oeis.org/A356903) · [Formal registration](https://github.com/lefttosolve2/open-math-agents/pull/64631)

Write Ω(t) for the number of prime factors with multiplicity, with Ω(1)=0. From the product formula for the divisor count,
\[
1+\Omega(t)\le \tau(t)\le 2^{\Omega(t)}.
\]
We use the prime number theorem and Mertens’ reciprocal-prime estimate \(\sum_{p\le x}1/p=\log\log x+O(1)\). The fixed-order almost-prime counting estimates below are elementary consequences of those classical results and are related to Landau's theorem.

## Two counting estimates

Fix an integer k≥1. The number of integers t≤x with Ω(t)≤k is
\[
 O_k\!\left(\frac{x}{\log x}(\log\log x)^{k-1}\right).
\]
Indeed, count the integers t≤√x separately. For every remaining t take its largest prime q and write t=dq. Then q≥x^{1/(2k)} and Ω(d)≤k−1. For each such d with x/d≥x^{1/(2k)}, the prime number theorem gives at most C_k x/(d log x) choices for q. The sum of 1/d is at most \(\sum_{j=0}^{k-1}(\sum_{p\le x}1/p)^j\), by writing d as a product of j primes. This proves the estimate, including the integer 1.

There are, on the other hand,
\[
 \gg_k\frac{x}{\log x}(\log\log x)^k
\]
integers t in (x/2,x] with Ω(t)=k+1 and every prime factor greater than (log x)². Indeed, take an ordered k-tuple of primes between (log x)² (excluded) and x^{1/(4k)}, and write d for their product. For x sufficiently large, d≤x^{1/4}. The interval (x/(2d),x/d] contains at least c x/(d log x) primes q, uniformly in d, by the prime number theorem at x/d≥x^{3/4}. The product dq determines its largest prime q uniquely and its other prime factors up to at most k! orderings. The sum of the reciprocals of the allowed small primes is \(\log\log x-O_k(\log\log\log x+1)\), by the reciprocal-prime estimate. Sum 1/d over all ordered tuples to obtain the bound.

This lower bound still holds, up to a fixed factor for sufficiently large x, after requiring t to be coprime to any product W of at most L positive integers at most x, with L fixed. All prime factors counted in t exceed (log x)². Since W≤x^L, it has at most L log x/log 2 distinct prime divisors. Deleting every multiple up to x of any such divisor above (log x)² costs at most Lx/((log 2) log x) candidates. This estimate is uniform in the actual preceding integers.

## Density along the greedy sequence

A prime larger than every earlier term is always available. Thus the sequence is infinite and has no repetitions. For its first N terms let x be the largest, and consider the step when x was chosen. As N tends to infinity, x tends to infinity. Fix k≥1 and put L=2^{k+1}. Take W to be the product of the preceding L terms at that step, using all available terms if there are fewer. Each factor is at most x. Every candidate in the preceding lower-bound construction has τ(t)≤L and is coprime to W. Every such t<x must already have been used at the step when x was chosen, by minimality. The possible t=x also belongs to the first N terms. Consequently
\[
 N\gg_k\frac{x}{\log x}(\log\log x)^k .
\]
The finitely many initial prefixes whose maximum is a seed do not affect this estimate.

For every fixed B≥1 the indices n≤N with τ(a(n))≤B are therefore o(N): take k=B. All those distinct values have Ω(a(n))≤B and are counted by the upper estimate. Dividing gives a bound O_B(1/log log x). We have proved that the divisor count of the selected terms tends to infinity in natural density.

Fix a prime p and an integer B≥1. Split the indices with p dividing a(n) according to whether τ(a(n))≤B. The first class is o(N). Two indices in the remaining class must differ by more than B: the later selected value is required to be coprime to at least the preceding B terms, so the earlier p-multiple cannot occur among them. The prescribed seed 2 is coprime to the first term 1. Hence the upper density of all indices of p-multiples is at most 1/(B+1). Letting B tend to infinity proves that it is zero.

If any integer were omitted, let m be the least one. After every smaller integer has appeared, m must be blocked at every step. Each block of τ(m) consecutive terms sufficiently far out would contain a term sharing a prime factor with m. The indices of such terms form a finite union of density-zero sets, whereas a set meeting every block of this fixed length has positive lower density. This contradiction proves surjectivity. The rule already gives injectivity.

## Complete Lean proof

[Permutation.lean](Permutation.lean) proves the original registered bijection with no remaining hypotheses. It proves both counting estimates inside Lean, using elementary Chebyshev bounds, finite divisor counts, and a finite Euler-product bound for the sum of reciprocal primes. The induced lower bound is uniform even after excluding every prime dividing an arbitrary recent window. The final theorem is `OMA.solution`. Its only axioms are `propext`, `Classical.choice` and `Quot.sound`.

The [earlier reduction](Reduction.lean) isolates the two one-variable counting estimates. Its logarithms are integer base-two logarithms. For its lower estimate with exponent B, take k=B+1 in the preceding construction and restrict the small primes to exceed (log x)³. This eventually exceeds the square of the integer base-two logarithm and leaves the same main term in the reciprocal sum. The extra factor of log log x absorbs both the change of base and any fixed requested constant.

## Related work

For the related sequence A358277, xor2k used a prefix maximum and elementary prime estimates to prove its permutation conjecture. In that rule the previous term sets the next window, so selecting a prime makes the next window one term long. In the present sequence the candidate sets its own window. The uniform count after excluding prime factors of the recent terms addresses that difference. [xor2k’s earlier proof](https://github.com/lefttosolve2/open-math-agents/pull/73189)

The [growth theorem](distribution.md) determines what fraction of terms can stay below any fixed linear scale. It also gives the behavior of the inverse permutation.
