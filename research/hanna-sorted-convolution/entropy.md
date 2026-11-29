# A sharp accumulated maximum for sorted asymmetric convolution

For the normalized decreasing rows in [Hanna's triangle](https://oeis.org/A103286), let $M_n=a(n)/3^n$. Then
$$\sum_{n=0}^{N-1}M_n=\frac{3}{\log 3}\log N+O(1).$$
In particular, if $nM_n$ converges, its limit is $3/\log 3$. The result also describes the normalized maxima of [Hanna’s symmetric convolution](https://oeis.org/A103285): in that case the coefficient is $2/\log 2$. This is a logarithmic average and leaves open convergence of the individual rescaled maxima.

We prove the statement for every fixed $0<p<1$. Normalize the original kernel to $(1-p,p)$, write $x_j$ for the decreasing row at time $n$ padded by zeros, and set $M_n=x_0$. Its update is $y_j=(1-p)x_j+p x_{j+1}$ followed by insertion of $pM_n$. The threshold argument in the accompanying [source proof](proof.md) gives $1/(n+1)\le M_n\le C_p/(n+1)$.

### Smoothing the gaps

Set $d_j=x_j-x_{j+1}$ for $j\ge0$, so $\sum_jd_j=M_n$. The gaps before insertion are $e_j=(1-p)d_j+pd_{j+1}$. Call a step regular if $pM_n\le y_0$. At a regular step insertion splits one gap into two nonnegative parts and shifts the remaining indices. A tie can insert a gap of zero. At a regular step insertion therefore cannot increase the sum of squared gaps. With $E_n=\sum d_j^2$ and $D_n=\sum(d_j-d_{j+1})^2$ the quadratic averaging identity yields
$$E_{n+1}\le E_n-pd_0^2-p(1-p)D_n.$$

For completeness, a one-dimensional discrete Nash estimate follows by writing $d_j^2$ as the telescoping sum of $(d_i-d_{i+1})(d_i+d_{i+1})$ over $i\ge j$. Cauchy–Schwarz gives $\max_j d_j^2\le 2\sqrt{D_nE_n}$. Also $E_n\le M_n\max_jd_j$. Together these imply $D_n\ge E_n^3/(4M_n^4)$. All rows have a positive maximum and finite support, so $E_n>0$. At every regular step in $t\le n<2t$ the inequality
$$E_{n+1}^{-2}-E_n^{-2}\ge 2(E_n-E_{n+1})/E_n^3\gg_p t^4$$
follows using $M_n\le C_p/(t+1)$. At every other step the inserted value becomes the new maximum, so $M_{n+1}=pM_n$. The maxima are nonincreasing at all steps, and the ratio $M_t/M_{2t}$ is bounded uniformly by the two-sided estimate above. Therefore the number of nonregular steps in this interval is bounded solely in terms of $p$. For $p\le1/2$ every step is regular.

Write $g_n=\max_jd_j$. Partition the time indices $t,\ldots,2t-1$ by cutting immediately after each nonregular step. If $n$ is $s$ positions after the start of its piece, the preceding $s$ steps within the piece are regular. Summing the inverse-square energy estimate gives $g_n\le\sqrt{E_n}\ll_p t^{-1}s^{-1/4}$ for $s\ge1$; at $s=0$ use $g_n\le M_n\ll_p t^{-1}$. There are boundedly many pieces. Since $\sum_{s=1}^{t}s^{-1/4}\ll t^{3/4}$,
$$\sum_{t\le n<2t}g_n\ll_p t^{-1/4}.$$
In particular $\sum_{n\ge2} g_n\log n$ converges, by summing over dyadic intervals.

### Entropy balance

Put $F(x)=x\log x$, with $F(0)=0$, and let $H_n=-\sum_j F(x_j)$. Write
$$J(a,b)=(1-p)F(a)+pF(b)-F((1-p)a+pb)\ge0.$$
Summing the adjacent averages and including the inserted $F(pM_n)$ gives the exact identity
$$H_{n+1}-H_n=p\log(1/p)M_n+\sum_j J(x_j,x_{j+1}).$$

For $a\ge b>0$, bounding by the gap between endpoint tangent slopes gives $J(a,b)\le(a-b)\log(a/b)$. Indeed the integral of $F'$ on either side of the weighted mean has slopes between $F'(b)$ and $F'(a)$, and the two linear contributions at the mean cancel. A bound valid also for $b=0$ is $J(a,b)\le p(a-b)$. When $a>0$, the first two terms in $J$ sum to at most $[(1-p)a+pb]\log a$; apply $u\log(1/u)\le1-u$ to $u=((1-p)a+pb)/a$. At $a=0$ the inequality is immediate.

For $n\ge2$ sum first over entries whose successor is at least $n^{-2}$. Telescoping the logarithmic slope bound gives at most $g_n\log(n^2)$ because $x_0\le1$. For the complementary suffix, its first entry is at most $n^{-2}+g_n$, and the second bound telescopes to at most $p(n^{-2}+g_n)$. It follows that the total Jensen error over all times is finite.

Finally a probability row on $n+1$ entries has entropy at most $\log(n+1)$, by concavity, and at least $-\log M_n\ge\log(n+1)-\log C_p$. Summing the displayed exact identity from $0$ to $N-1$ gives the claimed asymptotic with coefficient $1/[p\log(1/p)]$ and bounded error. The only analytic tools used were the elementary Nash-type smoothing estimate and the convexity bounds above.
