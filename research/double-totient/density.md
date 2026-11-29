# An upper bound for the number of solutions of Firoozbakht’s double-totient equation

Let S(X) count all positive integers n≤X satisfying σ(n)=2n−3φ(φ(n)). For each ε>0,
\[
 S(X)\ll_{\varepsilon}\frac{X}{(\log X)^{1-\varepsilon}}\qquad (X\ge3).
\]
The estimate includes both prime and composite terms, with no restriction on the number of prime factors. [Firoozbakht’s sequence A110074](https://oeis.org/A110074)

**A counting lemma.** Suppose a set of integers E has the following property for primes outside a fixed finite set. Whenever a prime p occurs to exponent exactly one in a member of E, its residue class modulo a fixed integer M belongs to a set comprising a fraction δ of the reduced classes. Then
\[
 \#\{n\le X:n\in E\}\ll_M X(\log X)^{\delta-1}.
\]
The implied constant may also depend on the exceptional primes. To see this, take the multiplicative indicator f allowing exponent one at the permitted primes and allowing every exponent ≥2 at every prime. This majorizes the indicator of E. By Mertens’ theorem for arithmetic progressions and the convergence of the prime-power tail,
\[
 \sum_{m\le X}\frac{f(m)}m
 \le \prod_{p\le X}\left(1+\frac{f(p)}p+\sum_{k\ge2}\frac1{p^k}\right)
 \ll_M (\log X)^\delta .
\]
Chebyshev’s bound gives ∑_{p^k≤y} k log p ≪ y for y≥1. Indeed the k=1 term is O(y) and the higher powers contribute O(√y log²(2y)). Expanding log n over its exact prime-power divisors and dropping the resulting coprimality conditions gives
\[
 \sum_{n\le X} f(n)\log n
 \le \sum_{m\le X} f(m)\sum_{p^k\le X/m} k\log p
 \ll X\sum_{m\le X}\frac{f(m)}m.
\]
Use log n≥(log X)/2 for n≥√X, and count smaller n trivially. This proves the lemma. [K. S. Williams, *Mertens’ theorem for arithmetic progressions*](https://doi.org/10.1016/0022-314X(74)90032-8)

**Primes missing from the double totient.** Write T(n)=φ(φ(n)). Fix an odd prime ℓ and 0<ε<1. Choose finitely many primes q≡1 modulo ℓ such that ∏_q(1−1/(q−1))<ε. Such a choice is possible by divergence of the reciprocal-prime sum in that progression. If ℓ does not divide T(n), then no prime divisor p of n can be 1 modulo any selected q. Otherwise q divides p−1, and p−1 divides φ(n), so q−1 divides φ(φ(n)). This forces ℓ to divide T(n). By the Chinese remainder theorem the fraction of reduced residue classes of p which avoid 1 at every q is precisely the displayed product. The counting lemma bounds the number of n≤X with ℓ not dividing T(n) by O_{ℓ,ε}(X/(log X)^{1−ε}). This is the elementary prime-chain mechanism also used in the study of typical divisibility of totients. [P. Pollack and C. Pomerance, *Phi, Primorials, and Poisson*](https://math.dartmouth.edu/~carlp/ppp7.pdf)

**The remaining solutions.** Choose a fixed finite set R of odd primes with
\[
 4\exp\left(-\sum_{\ell\in R}\frac1{\ell-1}\right)<\varepsilon.
\]
The preceding estimate deals with all n missing even one ℓ∈R from T(n). For the rest, split the solutions according to U={ℓ∈R: ℓ divides n}. Every solution is deficient, since T(n)>0. Consequently
\[
 \prod_{\ell\in U}(1+1/\ell)\le\sigma(n)/n<2,
 \qquad
 \sum_{\ell\in U}\frac1{\ell-1}\le2\sum_{\ell\in U}\log(1+1/\ell)<2\log2 .
\]
Here 1/(ℓ−1)≤2/(ℓ+1)≤2 log(1+1/ℓ) for ℓ≥3. For ℓ∈R outside U, the equation gives σ(n)≡2n modulo ℓ, which is nonzero. Thus p≡−1 modulo ℓ cannot occur to exponent one in n, because p+1 would divide σ(n). Again the Chinese remainder theorem gives the allowed fraction of reduced prime classes, now
\[
 \prod_{\ell\in R\setminus U}\left(1-\frac1{\ell-1}\right)
 \le \exp\left(-\sum_{\ell\in R\setminus U}\frac1{\ell-1}\right)
 <4\exp\left(-\sum_{\ell\in R}\frac1{\ell-1}\right)<\varepsilon.
\]
Applying the counting lemma to each of the finitely many possible U proves the theorem. All moduli are fixed after choosing ε, so the argument requires no uniform estimate in an increasing modulus.
