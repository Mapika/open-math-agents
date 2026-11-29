# A common mean for the first squarefree multipliers

For either sign let $M_\pm(n)$ be the first positive integer $k$ for which $kn\pm1$ is squarefree. Their averages over $1\le n\le X$ converge to the same finite real number. This proves Aidan Markey's common-limit conjecture. Robert Israel noted existence and unboundedness for the minus sign, and Charles Greathouse gave the corresponding observation for the plus sign. [A399381](https://oeis.org/A399381) · [A399382](https://oeis.org/A399382) · [registered statement](https://github.com/lefttosolve2/open-math-agents/pull/19731)

## Bounded tests

Fix $K$. If we test squarefreeness of $kn\pm1$ only at primes $p\le Y$, simultaneously for $1\le k\le K$, the tests are periodic in $n$ modulo $\prod_{p\le Y}p^2$. Reflection of $n$ modulo this period exchanges the signs. Removing the prime cutoff changes an outcome, among $n\le X$, for at most
$$
 O_K\left(X\sum_{p>Y}p^{-2}+\sqrt X+1\right)
$$
indices: each invertible $k\bmod p$ gives one residue class modulo $p^2$, and the largest relevant prime for a positive value is at most $\sqrt{KX+1}$. The single zero value may be treated separately. Sending $X$ then $Y$ to infinity gives identical limiting distributions for every bounded truncation of the two first multipliers.

## A bound valid for each index

Heath-Brown proved that for any reduced residue class $a\bmod q$ its least positive squarefree representative is $\ll_\epsilon q^{13/9+\epsilon}$. For $n\ge3$, take $q=5n$ and choose $j\in\{1,2\}$ for which $jn\pm1$ is coprime to 5. This is possible even when $5\mid n$, and the representative is already coprime to $n$. Its least positive residue modulo $5n$ lies strictly between 1 and $5n$, so no positive squarefree representative in that class equals 1. Every such representative equals $kn\pm1$ with positive $k$. Choosing $\epsilon<23/50-4/9$ and absorbing constants gives
$$
 M_\pm(n)\ll n^{23/50}.
$$
The two remaining indices have finite first multipliers by inspection. This argument avoids using 1 as a witness for the plus sign. [Heath-Brown (1982), *The least square-free number in an arithmetic progression*](https://doi.org/10.1515/crll.1982.332.204)

## Bounds for long initial failures

For either sign put $D_X(K)=X^{-1}\#\{1\le n\le X:M_\pm(n)>K\}$, with $X,K$ positive integers. Fix sufficiently small absolute $c>0$ and set $T=cK\log K$. For every sufficiently large $K$ and each $n$ counted in $D_X(K)$, at least $cK$ distinct indices $K/2<k\le K$ have a prime $p>T$ with $p^2\mid kn\pm1$. Indeed, for $p\le\sqrt K$ the covered indices are at most
$$
 (K/2)\sum_p p^{-2}+O(\sqrt K) ,
$$
where $\sum_p p^{-2}\le\sum_{j\ge2}j^{-2}<2/3$. Primes dividing $n$ cover no indices. Each prime between $\sqrt K$ and $T$ covers at most one, and $\pi(T)\ll T/\log T\ll cK$ with an absolute constant, by Chebyshev. Choosing $c$ small proves the assertion.

First sum the incidences by fixing $k,p$. The congruence has at most $X/p^2+1$ solutions, and $p\le\sqrt{XK+1}$. Dividing the number of incidences by $cKX$, and using $\sum_{p>T}p^{-2}\ll 1/(T\log T)$ by Chebyshev and partial summation, gives
$$
 D_X(K)\ll \frac{1}{K(\log K)^2}+\sqrt{K/X}.
 \tag{1}
$$

For $X^{1/4}\le K\ll X^{23/50}$ we use a second estimate. Split the primes $T<p\le\sqrt X$ into intervals $P<p\le2P$, starting at $P=T$. For a fixed $k$ in the indicated half-interval write $kn\pm1=p^2 j$, where $1\le j\le (Xk+1)/P^2$. For each such $j$, the prime $p$ lies in a unit residue class $a\bmod k$ with $ja^2\equiv\pm1\pmod k$. For one complete block of $k$ values of $j$, the number of pairs $(j\bmod k,a\bmod k)$ satisfying this condition is exactly $\varphi(k)$: each unit $a$ determines precisely one $j$. Since $P\le\sqrt X$, at most $O(X/P^2)$ complete blocks cover the admissible $j$. In each indicated unit class Brun–Titchmarsh bounds the number of primes by $O(P/(\varphi(k)\log(P/K)))$, since $P/K\ge c\log K$. Each choice of $k,p,j$ determines at most one $n$. Summing over $k$ and dyadic $P$ therefore gives at most $O(XK/(T\log(T/K)))$ incidences here. [Montgomery and Vaughan, *The large sieve*](https://doi.org/10.1112/S0025579300004708)

For $p>\sqrt X$, sum instead over products $l=kn\le XK$. Overcount $l$ by the number of positive multiples $l\pm1$ of those prime squares. There are $\ll XK\sum_{p>\sqrt X}p^{-2}\ll K\sqrt X$ with multiplicity. Each $l$ can arise from at most $d(l)\ll_\epsilon X^\epsilon$ pairs $(k,n)$, by the divisor bound and $K\ll X^{23/50}$, adjusting its exponent. The zero case is excluded by $k>K/2$. Thus
$$
 D_X(K)\ll_\epsilon \frac{1}{K\log K\log\log K}+X^{-1/2+\epsilon}.
 \tag{2}
$$

## Passing to ordinary means

For a dyadic cutoff $A$, the difference between the sample means of $M$ and $\min(M,A)$ is bounded by $\sum_K 2K D_X(K)$ over dyadic $K\ge A$ up to $O(X^{23/50})$. By (1), the range $A\le K<X^{1/4}$ contributes $O(1/\log A+X^{-1/8})$. In the remaining range use (2). There are $O(\log X)$ dyadic scales, each with $\log K\gg\log X$, so the first term after multiplication by $K$ sums to $O(1/\log\log X)$. The second sums to $O_\epsilon(X^{-1/2+23/50+\epsilon})=o(1)$ with $\epsilon<1/25$. Taking first the upper limit in $X$ and then $A\to\infty$ makes the entire truncation error vanish. The identical bounded-truncation limits consequently converge to a finite number, and both ordinary means converge to it. This proves the precise registered common-limit statement.
