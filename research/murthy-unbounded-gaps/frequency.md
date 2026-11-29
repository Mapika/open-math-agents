# Frequency of large jumps in Murthy's prime-signature sequence

Let $T(n)$ be the least integer greater than $n$ that is coprime to $n$ and has a different unordered multiset of positive prime exponents. Write $g(n)=T(n)-n$. Starting with $a_1=1$, set $a_{i+1}=T(a_i)$. For a fixed integer $K\ge1$, let $B_K(X)$ count the orbit terms $a_i\le X$ with $g(a_i)>K$, and put $W=\log\log X$. For every $\varepsilon>0$,
$$
 B_K(X)\ll X/\sqrt W\quad\text{for all sufficiently large }X,
 \qquad B_K(X)\gg_{K,\varepsilon}X/W^{1/2+\varepsilon}
 \quad\text{outside a set of logarithmic density zero in }X .
$$
In particular the logarithmic exponent $\log(X/B_K(X))/\log W$ tends to $1/2$ in logarithmic density. The estimate $B_K(X)=X^{1-o(1)}$ also holds at every sufficiently large endpoint. The orbit itself has natural density one. More precisely, for every fixed $0<\varepsilon<1/2$ the number of omitted positive integers through $X$ is $O_\varepsilon(X/W^{1/2-\varepsilon})$. In particular $a_i/i\to1$. [Murthy's A077214](https://oeis.org/A077214)

**Moments of the successor gap.** For every fixed $s>0$,
$$
\frac1X\sum_{n\le X}g(n)^s\ll_s 1
$$
for all positive integers $X$. Take $n$ uniformly from $1,\ldots,X$. Let $p$ be its least prime nondivisor and $e$ the least positive integer absent from its multiset of exponents. For every $v\ge2$, $\Pr(p>v)\le1/\prod_{q\le v,\ q\text{ prime}}q\ll\exp(-c v)$ by Chebyshev's bound. If $e>t$, then for each integer $2\le j\le t$ a distinct prime $q_j$ divides $n$ to exponent $j$. Summing $1/\prod q_j^j$ over distinct tuples, then dropping distinctness, gives
$$
\Pr(e>t)\le\prod_{j=2}^t\sum_{k\ge2} k^{-j}
       \le\prod_{j=2}^t 3\,2^{-j}\ll\exp(-c' t^2).
$$
The displayed factor bound follows by adding the term $2^{-j}$ to $\int_2^\infty u^{-j}\,du$. Each divisibility bound is valid uniformly in $X$, since $\lfloor X/d\rfloor/X\le1/d$. Consequently $F=p^{e+1}$ has bounded moments of every fixed order. Indeed $s(e+1)\log p\le\delta(e+1)^2+s^2(\log p)^2/(4\delta)$, and Cauchy–Schwarz with sufficiently small $\delta>0$ applies to the two exponential tails. This uses no independence assumption.

If a positive integer $h$ satisfies $h\equiv p^e-n\pmod F$, then the exponent of $p$ in $n+h$ is exactly $e$. The class is a unit since $p\nmid n$. Any prime $h$ in that class that does not divide $n$ is a permitted increment. Use Linnik's theorem in the form that the least prime in each reduced class modulo $D\ge2$ is at most $C D^L$ for fixed absolute $C,L>0$. [Heath-Brown, *Zero-free regions for Dirichlet L-functions, and the least prime in an arithmetic progression*](https://doi.org/10.1112/plms/s3-64.2.265)

Fix $0<\eta<1/(2L)$. For sufficiently large $H$, if $F\le H^\eta$, take a prime $H^\eta<q\le 3H^\eta$ by Bertrand's postulate. For each fixed such modulus $F$ and fixed unit class $u\bmod F$, combine $u$ with each of the $q-1$ nonzero classes modulo $q$. The least prime from each combined class is at most $C(3H^{2\eta})^L\le H$, and the $q-1$ resulting primes are distinct. For a given $n$ with $g(n)>H$, $F\le H^\eta$ and $u\equiv p^e-n\pmod F$, all these primes must divide $n$. The product divisibility event has probability at most $2^{-(q-1)}$. Choosing $q$ independently of $n$ and taking the union over $O(H^{2\eta})$ possible pairs $(F,u)$ bounds this part of the tail. Markov's inequality applied to arbitrarily high moments of $F$ bounds the other part. Thus $\Pr(g(n)>H)\ll_A H^{-A}$ for every $A>0$, uniformly in $X$. Summing this tail (or integrating it) proves the claimed moments.

**Counting visited and skipped integers.** Consecutive integers are coprime. Hence $g(n)>1$ forces $n$ and $n+1$ to have the same signature, in particular $\omega(n)=\omega(n+1)$. Tenenbaum's two-linear-form upper bound gives $O(X/\sqrt W)$ such integers through $X$. For completeness, on $[x,2x)$ split into classes modulo $2$, divide the even linear form by $2$, and note that the two primitive forms have no fixed prime divisor in their product. Their counts of distinct primes must differ by at most one. Setting $w=\log\log x$, the product upper bound for prescribed counts $1\le k_i\le5w$ in Tenenbaum's Theorem 1, (2) and remark (ii) gives a product of two shifted Poisson probabilities $e^{-w}w^{k_i-1}/(k_i-1)!$, times $O(x)$. Their sum for $|k_1-k_2|\le1$ is $O(w^{-1/2})$ by the Poisson maximum. The larger-count tail costs $O(x\log x/2^{5w})$ by the divisor summatory bound. Summing dyadically down to $\sqrt X$ suffices. This proves the asserted upper bound for every $B_K$. [Tenenbaum](https://arxiv.org/abs/1710.04877)

Each omitted integer belongs to the open interval of exactly one jump starting at some $a_i\le X$. Thus the omitted count is at most $\sum_{n\le X,\,g(n)>1}g(n)$. Hölder with a fixed $r>1$ bounds this by $O_r(XW^{-(1-1/r)/2})$ using the moment estimate. Taking $r$ large proves the density statement.

For the lower bound increase $K$ to at least $3$. The companion unboundedness proof gives good scales $x$ with $\gg_K x/(\sqrt{w}(\log w)^2)$ integers $z\in[x,2x)$, $w=\log\log x$, satisfying all three properties below. This is the prescribed-core estimate of Tao and Teräväinen followed by removal of three- and four-shift coincidences using Tenenbaum. [Companion proof](https://github.com/Mapika/open-math-agents/blob/fcdc2a841ac909f2b70cadd0a420dd2db698ba98/research/murthy-unbounded-gaps/proof.md) · [Tao–Teräväinen, (4.5)](https://arxiv.org/abs/2512.01739v2)

1. Every prime at most $K$ divides $z$.
2. The integers $z,z+1$ are squarefree with $\omega(z)=\omega(z+1)$.
3. The number $\omega(z-1)$ differs from $\omega(z)$ and from $\omega(z-d)$ for every $2\le d\le K+1$.

If $z-1$ belongs to the orbit, its successor is $z$, and $g(z)>K$ by the first two properties. Charge the candidate $z$ to that jump starting at $z$. Otherwise let $y$ be the last orbit term before $z-1$, so $y<z-1<T(y)$. If $g(y)\le K$, then $y=z-d$ for $2\le d\le K+1$ and $\gcd(y,z-1)=\gcd(d-1,z-1)=1$ by property 1. Property 3 gives different signatures, which would make $z-1$ admissible from $y$. Thus $g(y)>K$, and we charge $z$ to $y$. A starting point $y$ receives at most $g(y)+1\le2g(y)$ charges, including a possible charge from $z=y$ itself. All starts are at most $2x$. Another application of Hölder now gives
$$
\frac{x}{\sqrt w(\log w)^2}
 \ll_K B_K(2x)^{1-1/r}
           \left(\sum_{n\le2x}g(n)^r\right)^{1/r}
 \ll_r B_K(2x)^{1-1/r} x^{1/r},
$$
where the last bound also retains the fixed $K$ dependence. Choose $r$ sufficiently large, then absorb the powers of $\log w$ into $w^\varepsilon$. This proves the lower bound at every good endpoint $2x$.

**Exceptional endpoints.** For each large $Y$ choose the common small-prime cutoff $\lfloor\log\log\sqrt Y\rfloor$ in the companion argument. Tao–Teräväinen (4.1) and (4.5) bound the integrated absolute error on $[\sqrt Y,Y]$ by $O_K(\kappa\log Y/(\log\log Y)^c)$ for some absolute $c>0$. Markov at half the main term $\kappa$ leaves an exceptional set of logarithmic measure $O_K(\log Y/(\log\log Y)^c)$. Both the squarefree cleanup and the nearby collision removal are uniform throughout this interval, since $\log\log x=\log\log Y+O(1)$. All implicit constants in the good-endpoint bound can therefore be fixed independently of $Y$.

To sum the exceptional measures through $2Y$, divide the logarithmic coordinate into successive intervals with upper endpoints $2^{-j}\log Y$, stopping when it falls below $\sqrt{\log Y}$. On all the retained intervals $\log\log(Y^{2^{-j}})\ge (\log\log Y)/2$, and the numerators sum to at most $2\log Y$. The initial remainder has logarithmic measure $O(\sqrt{\log Y})$. Multiplying a scale by two preserves logarithmic measure. This proves the density-zero exception, even with total exceptional measure $O_K(\log Y/(\log\log Y)^c)$ for fixed $K,\varepsilon$ and sufficiently large $Y$. The upper bound holds at every endpoint. Taking arbitrarily small fixed $\varepsilon$ proves convergence in logarithmic density of the stated exponent.

For the pointwise weaker estimate, the last portion of $[\sqrt Y,Y]$ of logarithmic length $2C_K\log Y/(\log\log Y)^c$ contains a good scale once $C_K$ exceeds the preceding exceptional-measure constant. At this scale $x\ge Y^{1-2C_K/(\log\log Y)^c}$. Monotonicity $B_K(2Y)\ge B_K(2x)$ and the good lower bound yield $B_K(2Y)\ge Y^{1-o(1)}$ at every sufficiently large $Y$.
