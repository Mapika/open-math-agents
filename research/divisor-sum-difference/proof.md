# The maximum and the last nonnegative term of Krizek’s divisor-sum difference

Let σ(k) be the sum of the positive divisors of k. Krizek’s sequence subtracts the number of positive integers at most n that are missing from the image of σ from the number of inputs k with σ(k) ≤ n. Its maximum is **15**, attained exactly at **195, 403 and 434**. Its last nonnegative term occurs at **686**. Erdős and Dressler’s asymptotic for the input count, together with zero density of the image due to Niven and Rao–Murty, already implies eventual negativity. Here an explicit bound and a finite certificate determine both sharp claims. [Original conjecture](https://oeis.org/A202275) · [Input-count literature](https://oeis.org/A074753) · [Image-density literature](https://oeis.org/A002191)

Let I(x) count inputs with σ(k) ≤ x, and J(x) count distinct positive values of σ up to x. Then a(n)=I(n)+J(n)−n. Set N=300,000,000. A finite inclusion–exclusion bound on reciprocal divisors gives I(x)<0.682061x for every x≥N. [Derivation and exact rational certificate](input-bound.md)

**The image bound.** Values divisible by four contribute at most x/4 to J(x). An odd divisor sum requires its input to be a square or twice a square, by multiplicativity and parity of the prime-power sums. Such values contribute at most 2√x because k≤σ(k).

If σ(k) is 2 modulo 4, exactly one odd prime p in k has odd exponent e. All other odd primes have even exponent. Since 2 divides σ(p^e) exactly once and p+1 divides σ(p^e), necessarily p ≡ 1 modulo 4. Write k=2^a p t², with t odd, allowing p to divide t. The two distinct divisors p t² and t² of the odd part give
\[
\sigma(k)\ge (2^{a+1}-1)(p+1)t^2.
\]
With d=(2^(a+1)−1)t², each pair (a,t) therefore contributes at most π(x/d;4,1) candidate primes. Counting the inputs gives an upper bound on the number of distinct image values.

For all z>0 the elementary bound π(z;4,1)≤z/4 follows by counting 5,9,13,… . Bennett, Martin, O’Bryant and Rechnitzer give, for z≥800,
\[
\pi(z;4,1) < \frac{z}{2\log z}\left(1+\frac{5}{2\log z}\right).
\]
The bound for the ratio decreases with z. For 0≤a≤12 and odd 1≤t≤101, put T=⌊N/d⌋. When T≥800, use the smaller of 1/4 and the analytic ratio evaluated with L=(69/100)⌊log₂ T⌋ in place of log z. This replaces the denominator by a lower bound because log 2>69/100, as follows from the first two terms of the power series for 2 arctanh(1/3). When T<800 use 1/4. Calling the resulting rational weight U, the contribution of a pair is at most xU/d for every x≥N. [Bennett et al., Corollary 1.6](https://personal.math.ubc.ca/~gerg/papers/downloads/EBPAP.pdf)

For the omitted pairs use π(z;4,1)≤z/4. The sum of 1/(2^(a+1)−1) over all a≥0 is at most 2, and its tail at a≥13 is at most 1/4096. The sum of 1/t² over positive odd t is less than 2. For odd t≥103 the integral comparison on intervals [t−2,t] gives a tail at most 1/(2·101). Thus the omitted pairs contribute at most x(1/101+2/4096)/4. Summing the 663 rational weights and adding this tail gives less than **0.0667x**. [Reproducible exact arithmetic](image-bound.py)

Consequently J(x)≤x/4+0.0667x+2√x. For x≥N, 2√x≤x/8000, and 0.682061+0.25+0.0667+1/8000<1. This proves a(n)<0 for every n≥N.

**The finite prefix.** Enumerate σ(k) for 1≤k≤N and count each value up to N in a histogram h. Since σ(k)≥k, subsequent inputs cannot change this histogram. The running sums of h(j) and of the indicators h(j)>0 give I(n) and J(n) exactly. The supplied C++17 program factors the inputs in blocks and computes each prime-power divisor sum by its finite geometric series. It checks for histogram overflow. The prefix yields I(N)=201,824,664 and J(N)=45,663,917. The scan records the three maximizing positions and the last nonnegative index stated above. Compile with a C++17 compiler and execute with no arguments to reproduce the full prefix. [Finite checker](sigma.cpp)
