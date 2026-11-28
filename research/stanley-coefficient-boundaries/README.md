# A natural boundary for Stanley’s coefficient counts

Richard Stanley asked whether a rational generating function for integer weights tending to infinity implies rationality of the generating function counting coefficients of a fixed size in their partial products. For every digit bound there is a pair of geometric weight sequences for which **every fixed positive coefficient count has a natural boundary**. In the original binary case the weights are $1,1,2,3,4,9,8,27,\ldots$. [Stanley’s question](https://mathoverflow.net/questions/431075/a-conjectured-rational-generating-function)

**Prior result.** An earlier Lean submission, opened on 28 November 2026 at 21:41:56 UTC, refutes the general assertion for a different sequence, digit bound 1023, and coefficient one. Splitting its radix-1024 factors into ten binary factors also yields a binary counterexample: the expanded exponent sequence has rational generating function and the original counts are the regularly spaced subsequence. Our result gives explicit eventual coefficient formulas and their analytic boundary for two interleaved geometric sequences. Stanley’s earlier paper treats other coefficient statistics and particular weight sequences. [Earlier disproof](https://github.com/lefttosolve2/open-math-agents/pull/43967) · [Stanley’s paper](https://arxiv.org/abs/2101.02131)

## The formula

Fix $b\ge2$, use digit bound $r=b-1$, and put $q=b+1$. For $j\ge0$ take $G_{2j+1}=b^j$ and $G_{2j+2}=q^j$. The weights tend to infinity and have rational generating function $z/(1-bz^2)+z^2/(1-qz^2)$. Let $\nu_k(N)$ count coefficients equal to $k$ in
$$
 \prod_{i=1}^N(1+x^{G_i}+\cdots+x^{(b-1)G_i}).
$$
For any positive integer $k$, let $v_b(k)$ be the largest $j$ with $b^j\mid k$, including composite $b$. Set
$$
 g_j=\frac{q^j+b-1}{b},\qquad \beta=1-\log_q b,\qquad B_m=b^{\lfloor\beta m\rfloor}.
$$
For each fixed $b,k$, all sufficiently large $n$, and $s\in\{0,1\}$, the exact answer is
$$
 \boxed{\displaystyle\nu_k(2n+s)=\frac{2g_{v_b(k)}}{b^{s+1}} B_{n+s+1}.}
$$
In particular $\sum_{N\ge0}\nu_k(N)z^N$ has radius of convergence $b^{-\beta/2}$ and that circle is a natural boundary. It is transcendental even over $\mathbb C(z)$.

## Counting sliding intervals

For a prefix $2n+s$ the powers of $b$ supply each integer from zero to $L-1$ exactly once, where $L=b^{n+s}$. The powers of $q$ supply exactly the $b^n$ centers with $n$ base-$q$ digits in $\{0,\ldots,b-1\}$. A coefficient at $t$ counts the centers in $[t-L+1,t]$.

Number the centers from zero. The $i$th center $c_i$ is obtained by interpreting the base-$b$ representation of $i$ in base $q$. Carrying on increment gives
$$
 c_i-c_{i-1}=q^j-(b-1)(1+q+\cdots+q^{j-1})=g_j,\qquad j=v_b(i).
$$
Let $J=\lceil(n+s+1)\log_q b\rceil$ and $h$ satisfy $b^h>k+1$. Eventually $1\le J<n$ and $b^J>k$. Moreover
$$
 g_J\ge L,\qquad L-g_{J-1}\longrightarrow\infty.
$$
The first follows from $q^J>bL$, since consecutive integers $b,q\ge2$ are multiplicatively independent. For the second, $q^{J-1}<bL$. The difference $bL-q^{J-1}$ tends to infinity: for each fixed positive $d$, the equation $b^u-q^v=d$ has only finitely many solutions by the two-variable $S$-unit theorem, applied to $b^u/d$ and $-q^v/d$ with prime support dividing $bqd$. Dividing the difference by $b$ and subtracting $(b-1)/b$ proves the assertion. [Evertse and Győry on unit equations](https://arxiv.org/abs/1107.5756)

Group consecutive centers into $b^{n-J}$ clusters of size $b^J$, by their common high digits. Neighboring clusters are separated by at least $g_J\ge L$, hence their intervals $[c_i,c_i+L-1]$ are disjoint across clusters. Within a cluster, a block of $k+1$ consecutive gaps has length at most
$$
 g_{J-1}+k g_{h-1}.
$$
Indeed, all gaps within the cluster have order at most $J-1$ and at most one of the $k+1$ gap indices is divisible by $b^h$.

Eventually that total is at most $L$. A window containing exactly $k$ centers of a cluster must contain its first or last center. Otherwise, if those $k$ centers start at index $i$, the window must exclude both $c_{i-1}$ and $c_{i+k}$. This requires $t\ge c_{i-1}+L$ and $t<c_{i+k}$, contradicting the gap bound. At the left end of the cluster, viewed relative to the first center, the values of $t$ giving exactly the first $k$ centers form $[c_{k-1},c_k-1]$ since the fixed $c_k$ is eventually smaller than $L$. Their number is $g_{v_b(k)}$. Reflection about the middle of the cluster gives the same count at the right end (complement each of the low $J$ digits). The two counts are disjoint since the cluster has more than $k$ centers.

Thus $\nu_k(2n+s)=2g_{v_b(k)} b^{n-J}$. The identity $n-J=\lfloor\beta(n+s+1)\rfloor-s-1$ proves the formula.

## Singularities on the full circle

Write $B(w)=\sum_{m\ge0}B_m w^m$, with radius $\rho=b^{-\beta}$. For each integer $a$, equidistribution of the irrational rotation $m\beta$ gives
$$
 \lim_{M\to\infty}\frac1M\sum_{m<M} B_m\rho^m e^{-2\pi i a m\beta}
 =\int_0^1 b^{-u}e^{-2\pi i a u}\,du
 =\frac{1-b^{-1}}{\log b+2\pi i a}\ne0 .
$$
The integrand viewed on the circle is Riemann integrable. Abel summation gives the same limit for $(1-t)B(t\rho e^{-2\pi i a\beta})$ as $t\uparrow1$. Consequently $B$ is unbounded radially at a dense set of points of its convergence circle. This is the classical irrational-rotation mechanism for a natural boundary. [Breuer and Simon, Natural Boundaries and Spectral Theory](https://web.ma.utexas.edu/mp_arc/c/10/10-29.pdf)

By the formula for both parities, the full count series differs from
$$
 \frac{2g_{v_b(k)}}{b}\left(z^{-2}+\frac1b z^{-3}\right)B(z^2)
$$
by a Laurent polynomial. Its circle of convergence is $|z|=\sqrt\rho$. The displayed prefactor has no zero there since $1/b<\sqrt\rho$, so the square roots of the dense radial singularities are again dense radial singularities. This establishes the claimed natural boundary. An algebraic function has only finitely many possible singular points in the finite plane.

## Reproduction

Run `python3 check.py`. It compares full coefficient histograms from direct polynomial multiplication with an independent endpoint sweep, and checks the multiplicity formula wherever its explicit finite gap bounds apply. The limiting claims follow from the argument above.
