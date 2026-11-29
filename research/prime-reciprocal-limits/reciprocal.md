# Two reciprocal prime series and Kimberling's ratios

For each of the progressions 3 modulo 4 and 5 modulo 6 let $q_j$ be its primes in increasing order, starting at $j=0$. Write $Q(z)=\sum_{j\ge0}q_jz^j$ and $1/Q(z)=\sum_{j\ge0}b_jz^j$. For the first progression the limit of $b_{j+1}/b_j$ lies strictly between $-1.37081940586$ and $-1.37081940585$. For the second it lies strictly between $-1.24066419360$ and $-1.24066419359$.

The underlying OEIS sequences list the reduced integer numerators of these coefficients. Their consecutive ratios tend to **three** and **five** times the respective constants. This distinction reconciles the conjectural decimals with the formal targets and with Leshner's earlier exclusion of those decimals as *numerator* limits. Kimberling proposed the values in 2013. Flajolet used a dominant pole for the related Backhouse constant, whose denominator series starts $1,2,3,5,7,\ldots$. [A225128](https://oeis.org/A225128) · [A225130](https://oeis.org/A225130) · [Earlier numerator disproof](https://github.com/lefttosolve2/open-math-agents/pull/55273) · [Backhouse and Flajolet, summarized by Finch](https://oeis.org/A104225/a104225.pdf)

## An explicit majorant for the tail

For either progression, $q_j\le 10^{10}(j+1)^2$. Indeed set $y=j+1$ and $x=10^{10}y^2$. The explicit estimate for $\theta(x;m,m-1)$ of Bennett, Martin, O'Bryant and Rechnitzer gives $\theta(x;m,m-1)\ge x/3$ for both moduli. Here $\varphi(m)=2$, $x\ge8\cdot10^9$ and the error from $x/2$ is at most $x/(160\log x)$. Since each prime contributes at most $\log x$, the number of terms through $x$ is at least $x/(3\log x)\ge y$. The last inequality follows from $\log(10^{10}y^2)<26y$ for $y\ge1$. In particular $Q$ converges throughout the open unit disk. [Explicit bounds for primes in arithmetic progressions](https://arxiv.org/abs/1802.00085)

## Isolating every zero that could dominate the coefficients

Let $P(z)=\sum_{j<600}q_jz^j$. For each row construct the rational polynomial $H$ given in the certificate. Its coefficients are obtained by truncated division of $1-cz$ by $P$, rounding down at each recursion step to a multiple of $10^{-65}$. Only the rational coefficients and the checked inequalities matter. For $T(z)=\sum t_jz^j$ put $\|T\|_R=\sum |t_j|R^j$.

| Modulus | $R$ | degree of $H$ | certified upper bound on $\|HQ-(1-cz)\|_R$ |
|---|---|---|---|
| 4 | 0.74 | 100 | 0.013 |
| 6 | 0.81 | 350 | 0.001 |

The parameter $c$ in each row is the rational decimal specified in the script. On $|z|=R$, $|1-cz|\ge |c|R-1$, strictly larger than the corresponding upper bound. To verify the table we form every coefficient of $HP-(1-cz)$ by integer convolution. If $N=600$, the remaining contribution is at most $\|H\|_R$ times
$$
T_R=\frac{10^{10}(N+1)^2 R^N}{1-R((N+2)/(N+1))^2}.
$$
This follows by bounding the ratio of consecutive terms in the tail majorant. The same $T_R$ proves the signs of $Q(1/L)$ at the two endpoints $L$ in each stated interval. In the listed endpoint order the signs are positive then negative. All inequalities use exact integer or rational arithmetic. [Reproduce the certificate with Python 3](certify.py)

By Rouché's theorem $HQ$ has exactly one zero counted with multiplicity inside that circle, since $1-cz$ does. The sign change gives a real zero $t$ of $Q$ between those reciprocal endpoints. Thus $t$ is simple and is the only zero of $Q$ in that disk. The strict boundary estimate also excludes zeros on the circle itself.

## Extracting the limit

Subtract $1/(Q'(t)(z-t))$ from $1/Q(z)$. The difference extends holomorphically across $t$ and is holomorphic on a neighborhood of the closed disk of radius $R$. Cauchy's coefficient estimate gives
$$
 b_n=-\frac{t^{-n-1}}{Q'(t)}+O(R^{-n}).
$$
Since $|t|<R$, division of consecutive coefficients gives the limit $1/t$ and the two stated enclosures.

Finally, if $p=q_0$, write $C_n=p^{n+1}b_n$. The reciprocal-series recurrence gives $C_0=1$ and
$$
 C_n=-\sum_{j=1}^n q_j p^{j-1} C_{n-j}.
$$
These are integers, and $C_n\equiv(-q_1)^n\pmod p$. The second prime differs from $p$, so this congruence is nonzero. It follows that $C_n$ is the reduced numerator of $b_n$ for every $n$ and that its consecutive ratio tends to $p/t$.
