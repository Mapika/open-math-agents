# A range dichotomy for Sycamore's divisor walk

Let V be the set of distinct positive terms of [A355476](https://oeis.org/A355476), and let τ denote the number of positive divisors. Exactly one of the following holds.

* Every positive integer belongs to V and each integer at least two is visited infinitely often.
* For every ε>0 there is a constant Cε such that |V∩[1,X]|≤Cε X^ε for all X≥1. The walk tends to infinity and the series ∑_{v∈V}v^{−s} converges for every real s>0.

The result does not decide which alternative occurs or the order of first prime occurrences.

On its first visit, x sends the walk to τ(x). On visits of ranks 2 through k, it sends the walk to 2x through kx. Whenever a positive x is recurrent, for every fixed positive d the distinct terms xdp, for all sufficiently large primes p, are visited and their first visits dispatch to 2τ(dx). Thus 2τ(dx) is recurrent. For x≥13, every divisor apart from x and a possible x/2 is at most x/3, and 2τ(x)<x. Descent using d=1 reduces to x≤12. The powers 1,2,4,8 are already powers of two. At 3,5,7,11 the image is 4, at 6,10 the image is 8, at 9 it is 6, and at 12 choose d=2 to get 16. A recurrent 2^r reaches every 2^e with e≥r+1, whence first visits to those powers reach all integers at least r+2. For fixed m≥2, all sufficiently large p^{m−1} therefore occur, and their first visits give m infinitely often. This proves that the presence of any recurrent value yields the first alternative. In its absence the walk tends to infinity, since every finite initial segment of the positive integers has only finitely many visits.

Write c(x) for the total number of occurrences of x in the latter case. For every x≥1,
$$
\pi(c(x))\le x+c(2\tau(x)).
$$
Indeed the prime ranks p≤c(x) generate distinct terms xp. At most x primes divide x. At the first visit to any remaining xp the walk goes to 2τ(x), and these are distinct visits. This reasoning also holds when c(x) is zero or one.

We first bound c(x) by a fixed power. Chebyshev's lower bound gives π(K)≥√K for all sufficiently large K. The classical divisor estimate τ(x)=O_δ(x^δ) for each δ>0 implies 4τ(x)≤x^{1/4} for all sufficiently large x. Fix an integer X₀≥16 so that both bounds apply for arguments at least X₀. Choose an integer D≥8 large enough that c(x)≤(2x)^D for all 1≤x≤X₀. We prove that bound for every x by strong induction. At x>X₀ put y=2τ(x)<x. If c(x)>(2x)^D then
$$
 (2x)^{D/2}<\sqrt{c(x)}\le\pi(c(x))\le x+(2y)^D\le x+x^{D/4}\le 2x^{D/4},
$$
a contradiction. The cutoff X₀ was fixed before choosing D.

Now set L(X)=max_{1≤v≤X} τ(v). Each visited v≤X has a distinct first-visit index followed by one occurrence of τ(v)≤L(X). Thus |V∩[1,X]|≤∑_{j≤L(X)}c(j)≤2^D L(X)^{D+1}. For any ε>0 use the divisor bound with δ=ε/(D+1) to conclude. On dyadic intervals the sum of v^{−s} is bounded by a constant times ∑_k 2^{−ks/2}, on choosing ε=s/2.

In particular divergent harmonic sum of the visited *values*, or positive upper counting exponent, is equivalent to the full recurrence of every m≥2.

David James Sycamore proposed universal recurrence and the two prime-order assertions in 2022. The source observation that the visit after a new prime is 2, the programs of Michael De Vlieger, Michel Marcus and Michael S. Branicky, and Marcus's first 10,000 terms are recorded in the [original entry](https://oeis.org/A355476). The [registered Lean statement](https://github.com/lefttosolve2/open-math-agents/pull/65309) starts indexing at one and defines the multiplicity to include the current visit. The accompanying [Sycamore.lean](Sycamore.lean) imports that source and proves the qualitative equivalences and unconditional unboundedness. The quantitative sparsity argument above is a separate written deduction. For its classical divisor estimate, use τ(n)=∏_{p^a∥n}(a+1). At p≥2^{1/δ} one has a+1≤2^a≤p^{δa}; at each of the finitely many smaller primes the ratio (a+1)/p^{δa} is bounded independently of a. Chebyshev's classical bound π(x)≫x/log x supplies the other arithmetic input.
