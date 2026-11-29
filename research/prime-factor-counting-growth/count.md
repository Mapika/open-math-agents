# Counting the integers with ω(k) + Ω(k) = sopf(k)

Let $C(N)$ be the number of positive $k\le N$ whose number of prime factors, counted once with and once without multiplicity and then added, equals the sum of their distinct prime factors. Then, with natural logarithms,
$$
\log C(N)\sim \sqrt{\frac{\log N\,\log\log N}{\log 2}}.
$$
The [original entry](https://oeis.org/A396949) proposed cubic growth in $\log N$. An [earlier disproof](https://github.com/lefttosolve2/open-math-agents/pull/16199) already gives a fourth-power lower bound on a subsequence. We determine the logarithmic equivalent of the full counting function.

Write $X=\log N$, $B=X/\log 2$ and $M=2\sqrt{B/\log B}$. For a nonempty prime support $S$ of size $m$, the defining equation for $k=\prod_{p\in S}p^{e_p}$ is
$$
E:=\sum_{p\in S} e_p=\sum_{p\in S}(p-1),\qquad e_p\ge1.
$$
Since $k\ge 2^E$, we have $E\le B$. Let $p_j$ be the $j$th prime. By the prime number theorem $p_j\sim j\log j$, and summing gives $\sum_{j\le m}(p_j-1)\sim m^2\log m/2$. This sum is minimal among supports of size $m$. Substitution at $m=(1+\epsilon)M$ gives $(1+\epsilon)^2 B(1+o(1))$ for any fixed $\epsilon>0$, so every admissible support has $m\le(1+o(1))M$ uniformly.

**Upper bound.** The support alone has at most $\exp(O(\sqrt B))$ possibilities. Indeed its distinct positive parts $p-1$ sum to at most $B$. For $u=B^{-1/2}$ the number of such sets is at most
$$
e^{uB}\prod_{j\ge1}(1+e^{-uj})
\le \exp\!\left(uB+\frac1{e^u-1}\right).
$$
For a fixed support the number of positive exponent vectors is at most $\binom{\lfloor B\rfloor}{m}$, the number with sum at most $B$. This is bounded by $(eB/m)^m$. The function $y\log(eB/y)$ increases up to $B$, so the logarithm of the exponent count is at most $(1+o(1))M\log B/2$. The support entropy is lower order. The empty support contributes just $k=1$.

**Lower bound.** Fix $0<\epsilon<1/2$, take $m=\lfloor(1-\epsilon)M\rfloor$ and let $S$ consist of the first $m$ primes. Then $E\sim(1-\epsilon)^2B$. Take
$$
T=\left\lfloor\frac{\epsilon X}{2m\log p_m}\right\rfloor .
$$
Choose $1\le e_p\le T$ independently for the $m-1$ odd primes and set $e_2=E-\sum_{p>2}e_p$. Since $mT=O(X/\log p_m)=o(E)$, this gives a positive integer $e_2$ for all sufficiently large $N$. Each resulting product is admissible and
$$
\log k=E\log2+\sum_{p>2}e_p\log(p/2)
\le E\log2+\epsilon X/2<X
$$
eventually. All $T^{m-1}$ choices yield different integers by unique factorization. Since $\log m\sim\frac12\log B$ and $\log\log p_m=o(\log B)$, we have $\log T\sim\frac12\log B$. The lower limit of $\log C(N)/(M\log B/2)$ is at least $1-\epsilon$. Letting $\epsilon$ decrease to zero and substituting $B=X/\log2$ proves the formula.

The constant reflects the cost of the cheapest prime: in the lower construction almost all multiplicity is absorbed by the exponent of 2, while the other exponents supply the number of distinct choices.
