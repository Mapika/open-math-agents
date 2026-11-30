# A recurrent S(4,15) would have a Pisot unit as its limiting ratio

Write $u_0=4$, $u_1=15$, $u_{n+2}=\lfloor u_{n+1}^2/u_n\rfloor+1$ and put $a=u_{6000}$, $b=u_{6001}$. The closed interval $I=[b/a,(b+1)/a]$ contains no Pisot number of absolute algebraic norm greater than one. This statement has no degree restriction. Combined with the separate Salem exclusion, it shows that any eventual recurrence for this orbit has a Pisot unit as its limiting ratio. The existence of such a unit in the interval remains open in this work. [Boyd's 1993 question, p. 338](https://doi.org/10.1093/oso/9780198536680.003.0025)

The successive ratios increase from $R=15/4$. The increment at $j$ is at most $1/u_{j+1}$, so the sum of all future increments from $n$ on is at most $1/((R-1)u_n)<1/u_n$. Thus the limiting ratio lies in $I$. If $\theta\in I$ were a nonunit Pisot number with monic minimal polynomial $P$, its integer norm $|P(0)|$ would be strictly less than four: the product of the moduli of all conjugates is at most $\theta$, and $3.8115<\theta<3.8116$ throughout $I$. Hence its norm would be two or three. Since $|P(0)|>1$, $P$ cannot be proportional to its reciprocal. In particular neither reciprocal cancellation nor the constant-quotient exception can occur.

Use the integer Taylor-prefix exclusion for $S(3,8)$, on the new reciprocal interval $[a/(b+1),a/b]$. For $p=1/\theta$ put $P^*(z)=z^{\deg P}P(1/z)$, choose the sign in $f=\pm P/P^*$ so $f(0)>0$, and set $g=(p-z)f/(1-pz)$. The function $g$ is analytic and bounded by one on the disk, and the Taylor coefficients of $f$ are integers. Here $f_0=|P(0)|$ is prescribed, so the initial coefficient range in the Schur test is intersected with $\{2\}$ or $\{3\}$.

The checker evaluates the same interval for $p$ from exactly 6,000 orbit updates on every branch. The transfer-polynomial argument and the integer enclosures are those in the $S(3,8)$ proof. It computes the central coefficient using coefficient $n$ of the product of the denominator polynomial with the previously fixed Taylor prefix. The search partitions all its admissible prefixes at length ten, traverses each one once, and counts the shorter prefixes separately. When an interval calculation is inconclusive, the program retries the entire subtree at higher precision on the same closed interval. An unresolved comparison on the final attempt aborts the run. The two complete trees give:

| Absolute norm | Nodes, including empty root | Longest admissible prefix |
|---|---:|---:|
| 2 | 1,241,293 | 106 |
| 3 | 351 | 59 |

There is one longest prefix in each case and none at the next length. A genuine nonunit Pisot number supplies a prefix at every length, so neither norm occurs. Run `python3 nonunit.py --workers 16` with python-flint and assertions enabled; the parallelism is adjustable.
