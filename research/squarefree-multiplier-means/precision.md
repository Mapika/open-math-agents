# A certified value of the squarefree multiplier mean

The common mean in [Markey’s conjecture](proof.md) satisfies
$$
1.4694818876142946549<c<1.4694818876142946554.
$$
Rounded to eighteen decimal places, the common mean is **1.469481887614294655**. The interval refers to the limit of the ordinary means. The OEIS reports 1.4694863 for the first ten million terms of A399381. [Source](https://oeis.org/A399381)

Let $J=20$, and write $\rho_j$ for the limiting probability that none of the first $j$ multipliers succeeds. The common-limit proof shows that $c=\sum_{j\ge0}\rho_j$. For $S\subseteq\{1,\ldots,j\}$ put $s=|S|$. The probability that every coordinate in $S$ succeeds is an Euler product. For prime $p$, let $r_p(S)$ count the distinct invertible residues modulo $p^2$ among the elements of $S$. Inversion permutes units, so the factor at $p$ is $1-r_p(S)/p^2$. The Chinese remainder theorem gives the finite products, and the prime cutoff can be removed by the bounded-test argument in the proof. For $j\le J$ and $p>J$ the factor is simply $1-s/p^2$. Thus inclusion–exclusion computes every $\rho_j$ up to $J$ from integers and the $J+1$ real constants $T_s=\prod_{p>J}(1-s/p^2)$. The verifier groups subsets by their largest member and cardinality. Its weights for the primes up to $J$ have common denominator $\prod_{p\le J}p^2$.

For the constants define integers $a_m$ by $s^m=\sum_{d\mid m}d a_d$. They count primitive necklaces of length $m$ over $s$ symbols, by grouping words according to their least period. In particular $0\le a_m\le s^m$. Comparing logarithmic power-series coefficients gives the classical cyclotomic identity $1-sx=\prod_{m\ge1}(1-x^m)^{a_m}$. At $x=p^{-2}$ with $p>J$ all logarithmic terms have the same sign and converge absolutely. Writing $Z_m=\zeta(2m)\prod_{p\le J}(1-p^{-2m})$ yields $\log T_s=-\sum_{m\ge1} a_m\log Z_m$. [Moree, *The formal series Witt transform*](https://arxiv.org/abs/math/0311194)

Using $-\log(1-x)\le 2x$ for $0\le x\le1/2$ and the integral bound on $\sum_{n>J}n^{-2m}$, the absolute error after $M=32$ terms is at most
$$
2J\frac{(s/J^2)^{M+1}}{1-s/J^2}.
$$
The [verifier](precision.py) encloses the zeta values and logarithms by ball arithmetic and adds this explicit error before applying the exponential. It obtains $\rho_{20}<4.3321\cdot10^{-21}$.

For $21\le j\le114$ use $\rho_j\le\rho_{20}$. For $j\ge115$ use the independent-prime argument from the [first enclosure](comparison.md). At least $2j/5$ large primes must hit. Their expected number is at most $j/20$, since primes greater than $\sqrt j$ are odd and at least 11. Indeed $1/m^2<1/((m-1)(m+1))$ and the latter terms over odd $m\ge11$ telescope to $1/20$. Thus $\rho_j\le(0.35)^{2j/5}$ by the factorial moment bound and $e<2.8$. Grouping the tail in blocks of five gives a total from $j=115$ of at most $5(0.35)^{46}/(1-0.35^2)$. The final two integer comparisons in the verifier check the stated decimal endpoints. Run it with Python 3 and python-flint 0.8.0.
