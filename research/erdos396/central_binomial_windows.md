# The exact correction for a shifted central binomial coefficient

Put $B(n)=\binom{2n}{n}$, fix a window length $k\geq 0$, and write
$$
 P=\prod_{i=1}^k(n+i),\qquad Q=2^k\prod_{j=1}^k(2n+2j-1),\qquad d_k(n)=\gcd(P^2,Q).
$$
The elementary shift identity $P B(n+k)=Q B(n)$ follows by iterating
$(m+1)B(m+1)=2(2m+1)B(m)$. The [product-window comparison](https://erdosproblems.ai/wiki/research/methods/central_binomial_product_windows) uses this identity to compare the two conditions in density. Cancelling in the integer identity gives the following equivalence.
$$
 P\mid B(n+k) \quad\Longleftrightarrow\quad P^2/d_k(n)\mid B(n).
$$
Consequently **each** witness of $(n+k)!^2\mid(2n)!$ gives a witness at $n+k$ to Erdős 396 with $k$ terms (parameter $k-1$ in the source for $k>0$). Squaring $n!P=(n+k)!$ shows that $P^2\mid B(n)$. The converse already fails in the range of problem 727. For $n=559$ and $k=2$, $P=314160$ divides $B(561)$, while the remainder of $B(559)$ modulo $P^2$ is $24674126400$. Here $d_2(559)=12$.

## The largest possible correction

With the convention $(-1)!!=1$, define
$$
 W_j=(2j-1)!!\,(2(k-j)-1)!!=\prod_{i=0}^{k-1}|2i+2-(2j+1)|,\qquad
 L_k=\operatorname{lcm}_{0\leq j<k}W_j .
$$
For $k=0$ take the empty lcm to be one. Then the largest value of $d_k(n)$, over all $n\geq 0$, is
$$
 D_k=2^k L_k^2 .
$$
Every correction divides $D_k$. In particular $D_k$ is a period of $d_k(n)$. Frenkel and Pelikán give the classical resultant bound and period argument for monic integral polynomials. Here the multiplier has a different leading coefficient, and the direct divisibility argument below supplies the period. The formula evaluates the optimal common multiple for this particular pair. [Frenkel and Pelikán, Proposition 2](https://real.mtak.hu/70713/1/1608.07936v1.pdf)

**Upper bound.** The multiplier $Q$ has 2-adic valuation $k$. For an odd prime $p$, take a term $2n+t$ with largest $p$-adic valuation among $1\leq t\leq 2k$. Every term $2n+s$ of the opposite parity has its full $p$-part dividing $s-t$. If $t=2j+1$, the valuation of $P$ is at most that of $W_j$, since 2 is a unit. If $t$ is even, the valuation of $Q$ is at most that of a single column product $W_{k-t/2}$, by reflecting the offsets about $2k+1$. In either case the valuation of the gcd is at most $2v_p(L_k)$.

**Attainment.** For each odd prime $p\mid L_k$, select a column $j$ attaining $e=v_p(L_k)$. Require $2n+2j+1\equiv0\pmod{p^{2e}}$. Each opposite-parity difference $2i+2-(2j+1)$ has valuation at most $e<2e$. Hence the corresponding factor $n+i+1$ has exactly that valuation, and their product has valuation $e$. Thus $p^{2e}$ divides both $P^2$ and $Q$. For $k>0$, impose also $n\equiv-1\pmod{2^k}$. This supplies $2^k$ in both quantities. The Chinese remainder theorem imposes all these conditions simultaneously, proving attainment at infinitely many nonnegative indices. For $k=0$ both products are identically one.

For example, for $k=1,2,3,4$ the largest corrections are $2,36,1800,1587600$, respectively.

Finally, $P^2$ and $Q$ are integer polynomials in $n$. Reducing both modulo $D_k$ preserves their gcd with $D_k$. Since $d_k(n)\mid D_k$, this proves the asserted period. A 727 witness at each of an unbounded set of lengths would give unboundedly many 396 endpoints at every fixed length. An endpoint for a longer descending product also works for every shorter product. The criterion leaves open the existence of arbitrarily long windows in Erdős 396 and the infinitude required by Erdős 727. [Problem 396](https://www.erdosproblems.com/396) · [Problem 727](https://www.erdosproblems.com/727)

## Companion certificates for a witness search

Three standalone Lean files record local tests derived from Kummer's theorem. The [finite-prime progression](FinitePrimeCarry.lean) gives an explicit progression whose every member passes every prime in a prescribed finite set, with any requested valuation surplus. The [prime-power obstruction](WindowBarrier.lean) shows that if a witness contains a factor $p^a$ in the term $n-i$, with $p>2i$, then $p^{2a}\leq 2(n-i)$. The [binary threshold](BinaryThreshold.lean) gives 65,535 as the least endpoint passing the prime-2 test for an 18-term window. These tests filter a search for endpoints that satisfy divisibility at every prime. [Dehorty's search and barrier theorem](https://github.com/jdehorty/erdos396) · [Pomerance's middle-binomial divisor paper](https://math.dartmouth.edu/~carlp/amm2015.pdf)
