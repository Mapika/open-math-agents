# Unit-circle zeros of positive Fibonomial row polynomials

**STATUS: PARTIAL.** Ralf Stephan conjectured in [OEIS A010048](https://oeis.org/A010048) that the unsigned Fibonomial row polynomial is irreducible over the rationals for every positive even row index. Its [registered statement](https://lefttosolve.com/p/oeis-a010048) uses natural Fibonacci factorial quotients as coefficients. Write
$$
 P_n(x)=\sum_{k=0}^n {n\brack k}_F x^k,\qquad
 {n\brack k}_F = \frac{F_n!}{F_k!F_{n-k}!},\qquad F_s!=\prod_{i=1}^{s}F_i .
$$
Here the display uses the usual Fibonomial integers, with $F_1=F_2=1$. Their integrality follows, for example, from the Fibonacci binomial recurrence or the tiling interpretation in [Amdeberhan, Chen, Moll and Sagan](https://arxiv.org/abs/1306.6511). For positive even $n$, the complete list of rows having a unit-circle zero is $n=2,6$. The only cyclotomic factor in any positive even row is $x^2+x+1$, in row 2. Thus every even row from 4 on is free of cyclotomic factors. Rational factors of other types remain possible.

## A uniform lower bound

Let $n=2m$, let $C={2m\brack m}_F$, and set $r_j={2m\brack m-j}_F/C$ for $0\le j\le m$. Symmetry gives
$$
 T(t)=e^{-imt}P_{2m}(e^{it})/C=1+2\sum_{j=1}^m r_j\cos(jt),
 \qquad \frac{r_j}{r_{j-1}}=\frac{F_{m-j+1}}{F_{m+j}} .
$$
The rightmost quotient is nonincreasing with $j$. For $m\ge7$, write $u_s=F_s/F_{s+1}$. The map $u\mapsto1/(1+u)$ preserves the interval $[8/13,13/21]$ and $u_6=8/13$, so every $u_s$ with $s\ge6$ belongs to this interval. Also $u_s\le5/8$ for $s\ge5$. It follows that
$$
 61/100<r_1<62/100,\qquad 14/100<r_2<15/100,\qquad
 r_3/r_2\le(5/8)^5<1/10 .
$$
Indeed $r_1=u_m$, $r_2=u_m^2 u_{m-1}u_{m+1}$, and $r_3/r_2=u_{m-2}\cdots u_{m+2}$. For the second estimate, the fourth powers of the two interval endpoints lie strictly between $14/100$ and $15/100$. By monotonicity of the successive quotients, $2\sum_{j\ge3}r_j<2(15/100)/9=1/30$, with the sum ending at $m$.

Setting $c=\cos t$, the first three terms of $T$ give the quadratic $1+2r_1 c+2r_2(2c^2-1)$. It is increasing on $[-1,1]$ since $r_1>4r_2$. Consequently
$$
 T(t)>1-2(62/100)+2(14/100)-1/30=1/150
$$
for every real $t$ and $m\ge7$.

For the remaining rows requiring positivity, set $u=\min(1,r_1/(4r_2))$. The same quadratic takes its minimum at $c=-u$. Subtracting twice the whole remaining coefficient sum gives the following exact lower bounds, computable solely from the displayed recurrence for $r_j$.

| $m$ | $u$ | lower bound for $T(t)$ |
|---:|---:|---:|
| 2 | 3/4 | 7/24 |
| 4 | 1 | 69/910 |
| 5 | 1 | 173/17017 |
| 6 | 1 | 5312/149787 |

## Exceptional rows

$P_2(x)=1+x+x^2$. Directly from row six,
$$
 P_6(x)=x^3 q(x+x^{-1}),\qquad q(y)=y^3+8y^2+37y+44 .
$$
The derivative $3y^2+16y+37$ is strictly positive on the real axis. The unique real root lies in $(-2,-1)$ since $q(-2)=-6$ and $q(-1)=14$. Thus $P_6$ has exactly two unit-circle roots. The cubic $q$ is irreducible over the rationals because a rational root of this monic polynomial would be an integer. If either unit-circle root were a root of unity, the sum of that root and its inverse would be totally real: every embedding of its field extends to the cyclotomic field, in which each conjugate sum is twice a real cosine. Its irreducible cubic has two nonreal roots, which excludes this possibility.

## Prior evidence

[Upstream PR 132235](https://github.com/lefttosolve2/open-math-agents/pull/132235/files) identifies the second row with the third cyclotomic polynomial in Lean. The desk entry by hafidh561 reports exact factorization through even degree 120 as well as a bounded cyclotomic test. The uniform estimate here covers unbounded row indices. General identities for signed Fibonomial polynomials and for Gaussian binomials concern different polynomials. Separate roots on the unit circle from roots of unity: row six demonstrates the distinction.

To reproduce the rational bounds and exceptional rows from the original coefficient quotients, run `python3 search/OEIS/a010048/check.py` from the repository root.
