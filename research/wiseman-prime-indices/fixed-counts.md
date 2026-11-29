# Counting self-indexed sets with a prescribed number of marked prime factors

Let $p_j$ be the $j$th prime, starting at $p_1=2$. Fix a finite nonempty set $D$ of nonnegative integers and put $r=\max D$. Suppose $S$ is an infinite set of positive integers, $P=\{p_j:j\in S\}$, and, apart from finitely many initial decisions, $n\in S$ exactly when the number of its prime factors in $P$ belongs to $D$. The theorem holds with multiplicity counted throughout, or with distinct prime divisors counted throughout. Write $s_j$ for the increasing enumeration of $S$ and $A(x)$ for its count up to $x$. Then
$$
 A(x)\sim\frac{x}{\log\log x},\qquad s_j\sim j\log\log j.
$$
There is also an asymptotic down to an additive $o(1)$ for the reciprocal sum of the primes marked by this sequence. With $L=\log\log\log x$ and $C=\prod_{p\in P}(1-1/p)e^{1/p}>0$,
$$
 \sum_{p\le x,\ p\in P}\frac1p=L+r\log L+\log(C/r!)+o(1).
$$
The first-order density of the integers is independent of $D$. The coefficient of $\log L$ in the marked-prime sum recovers the greatest allowed count.

The theorem applies to Wiseman’s [distinct](https://oeis.org/A331912) and [multiplicity](https://oeis.org/A331784) at-most-one rules, his [exactly one distinct](https://oeis.org/A331913) and [exactly one with multiplicity](https://oeis.org/A331785) rules seeded by $1$, and the zero-count rules [including 1](https://oeis.org/A324695) and [excluding 1](https://oeis.org/A304360). For the exactly-one sets, $1$ belongs to $S$ and $j\in S$ implies $p_j\in S$, proving infinitude. For the zero-count sets, a finite $S$ would mark only finitely many primes and would accept almost all prime numbers, again proving infinitude. The at-most-one sets contain every prime. Sloane observed multiplicative closure for the zero-count rule excluding 1 in 2018. The at-most-one comparison was proved previously. [Companion proof](https://github.com/Mapika/open-math-agents/blob/e00bc93427d7923f89bde15e6fdc96e42a622bf9/research/wiseman-prime-indices/proof.md)

## The avoidance count

Write $H(x)=\sum_{p\in P,p\le x}1/p$ and $V(x)=\prod_{p\in P,p\le x}(1-1/p)$. We have $V(x)\sim C e^{-H(x)}$, since the logarithms of the factors of $C$ are absolutely summable. Suppose $H$ were bounded. The integers avoiding all marked primes would have positive natural density: finite-prime avoidance has density given by the finite product, and the remaining multiples up to $x$ cost at most $x\sum_{p>y,p\in P}1/p$. Fix $r$ distinct marked primes, possible since $S$ is infinite, and multiply every avoiding integer by their product, using the empty product for $r=0$. These products have exactly $r$ marked factors for either convention. Apart from finitely many exceptions they belong to $S$. Hence $s_j=O(j)$ and $\sum_j1/p_{s_j}$ diverges by the prime number theorem, a contradiction.

Conversely $A(x)=o(x)$. For each fixed $y$, a member of $S$, except for the stated finite set, has at most $r$ distinct marked prime divisors up to $y$. By the Chinese remainder theorem the density of integers satisfying this last condition is
$$
 V(y)\sum_{k=0}^r\ \sum_{p_1<\cdots<p_k\le y,\ p_i\in P}\prod_{i=1}^k (p_i-1)^{-1}
 \ll_r e^{-H(y)}(1+H(y))^r.
$$
Let $y$ tend to infinity. Since the number of marked primes up to $x$ equals $A(\pi(x))$, their relative density in the primes is zero. Partial summation on $[x^a,x]$ gives $H(x)-H(x^a)=o(1)$ for every fixed $0<a<1$: the summed prime count is $o(t/\log t)$ and $\int_{x^a}^x dt/(t\log t)=\log(1/a)$. Thus $V(x^a)/V(x)\to1$. Mertens’s product theorem also gives $V(x)\gg 1/\log x$.

Let $B(x)$ count positive integers avoiding all marked primes. The nonnegative multiplicative mean-value theorem of Wirsing yields $B(x)\sim xV(x)$. The indicator is completely multiplicative and bounded by one. Its weighted sum over primes $\sum_{q\le x} f(q)\log(q)/q\sim\log x$ follows from zero relative prime density by partial summation. The higher prime-power reciprocal sum converges and the count of all prime powers up to $x$ is $O(x/\log x)$. The exponent in Wirsing’s product formula is one, and Mertens’s formula cancels its prefactor. [Wirsing’s hypotheses as given in Elliott, §2](https://arxiv.org/abs/1603.03813)

## Exactly $k$ marked factors

Let $A_k(x)$ count the integers up to $x$ with exactly $k$ marked factors in the chosen convention. For every fixed $k$,
$$
 A_k(x)\sim xV(x)\,H(x)^k/k!.
$$
For $k=0$ this is the assertion for $B$. Take $k\ge1$, and write each integer as the product of its marked part $d$ and its avoiding cofactor. With multiplicity, list the $k$ prime factors of $d$ with repetitions. In the distinct convention list instead the $k$ full prime powers of $d$ with distinct bases. Take $y=x^{1/(2k)}$. When all listed factors are at most $y$ one has $d\le\sqrt x$, so $B(x/d)=(1+o(1))xV(x)/d$ uniformly.

The harmonic sum of these $d$ is asymptotic to $H(y)^k/k!$. For the distinct convention, assign each marked prime $p$ weight $w_p=\sum_{a\ge1,\,p^a\le y}p^{-a}$; then $\sum_p w_p=H(y)+O(1)$ and $\sum_p w_p^2=O(1)$. Removing tuples with two equal bases from the ordered $k$th power sum costs at most $\binom{k}{2}(\sum w_p^2)(\sum w_p)^{k-2}$ for $k\ge2$, after which each unordered tuple occurs $k!$ times. In the multiplicity convention take weights $1/p$ for marked $p\le y$. Repeated tuples, in either ordered or unordered sums, obey the same bound. The case $k=1$ uses the weight sum directly. Since $H(y)=H(x)+o(1)$ and $H(x)\to\infty$, the stated leading term follows for small factors.

For the remaining terms, if a listed factor is a prime power $p^a>y$ with $a\ge2$ in the distinct convention, the number of all multiples of all such powers is at most
$$
 x y^{-1/4}\sum_{p,\ a\ge2}p^{-3a/4}=O(x y^{-1/4})=o(xV(x)).
$$
Every other remaining integer can be written $pm$, with $p>y$ marked and $m$ containing at most $k-1$ marked factors. In the distinct convention we are in the case where the removed large prime occurs once. Summing first over $m\le x/y$ costs at most $O_k(x/\log x)\sum_m 1/m$ by the prime number upper bound at $x/m\ge y$. The latter harmonic sum is
$$
 \ll_k \prod_{q\le x,\ q\notin P\ \mathrm{prime}}(1-1/q)^{-1}\,(1+H(x))^{k-1}
 \ll_k (\log x)V(x)(1+H(x))^{k-1}.
$$
Indeed the unmarked part has the indicated Euler product upper bound. For the marked part use the sum of the first $k-1$ powers and the zeroth power of $\sum_{p\in P,p\le x}\sum_{a\ge1}p^{-a}=H(x)+O(1)$; this overcounts in either convention. Thus the remaining integers also have lower order. Summing $A_k$ for $k\in D$ leaves the single leading term $A(x)\sim (C/r!)xH(x)^r e^{-H(x)}$.

## Determining the marked-prime sum

Multiplying avoiding integers by a fixed squarefree product of $r$ marked primes also gives $A(x)\gg x/\log x$ by the bound for $B$. In particular $j\le s_j\ll j\log(2j)$ and $\log s_j\sim\log j$.

Define $G_r(t)=\int_1^t e^u/u^r\,du$, so $G_r(t)\sim e^t/t^r$. At a sufficiently large marked prime $p_n$ its composition with $H$ jumps by
$$
 (1+o(1))\frac{e^{H(p_n)}}{H(p_n)^r p_n}
 \sim \frac{C}{r!}\frac{1}{A(n)\log n}.
$$
This follows by the mean-value theorem, $p_n\sim n\log n$, and $H(p_n)-H(n)=o(1)$ since $p_n\le n^2$ eventually. At the mark indexed by $n=s_j$ we have $A(n)=j$. Summing the positive jumps to $x$ gives $G_r(H(x))\sim(C/r!)\log\log x$, since $\sum_{j\le J}1/(j\log j)\sim\log\log J$ and $J=A(\pi(x))\gg x/(\log x)^2$. Dividing the leading formula for $A(x)$ by $x$ and using this evaluation of $G_r$ gives $A(x)\sim x/\log\log x$. Taking $x=s_j$ gives the sequence asymptotic.

Finally $H-r\log H=L+\log(C/r!)+o(1)$. As $H\to\infty$, this implies $H/L\to1$ and hence $\log H=\log L+o(1)$. Substitution gives the asserted additive expansion.
