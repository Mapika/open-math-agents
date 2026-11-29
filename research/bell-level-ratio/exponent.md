# The polynomial exponent in the diagonal higher-order Bell number

Let $f(x)=e^x-1$, $B(n,H)=n![x^n]f^{\circ H}(x)$, and $N=n-1$. Uniformly when $H/n$ belongs to any fixed compact subinterval of $(0,\infty)$,
$$
 \log\frac{B(n,H)}{n!(H/2)^N}
 =-\frac{N}{3H}\log n+O(\log\log n).
$$
Consequently
$$
 \log B(n,n+s)
 =\left(2n-\frac56\right)\log n-(n-1)\log 2-n+O_s(\log\log n)
$$
for every fixed integer $s$. The cases $s=0,1$ establish the power $-5/6$ in the absolute growth conjectures for A139383 and A261280. This estimate leaves a polylogarithmic multiplicative uncertainty. The existence and values of Kotěšovec's proposed leading constants require finer control. [A139383](https://oeis.org/A139383) · [A261280](https://oeis.org/A261280)

Use Heinz's iterated-exponential encoding and the independent uniform word of $N$ gap levels in $[H]$ from the [adjacent-height proof](https://github.com/Mapika/open-math-agents/blob/854dd8499ed85b79ed2fbc9f07aaf339313cc901/research/bell-level-ratio/levels.md). Each branching vertex splitting at $r$ simultaneous gaps contributes $w_r=2^r/(r+1)!$ to the weight $W$. The normalized count on the left before taking logs is exactly $\mathbb E W$. The weight can also be computed gap by gap, in left-to-right order: a gap preceded by $j$ other gaps in its own simultaneous split contributes $2/(j+2)$. Two gaps belong to the same split precisely when their levels are equal and all intermediate levels are at least that level.

## Short intervals

For a word of $b$ gaps on $H$ levels let $J$ be the number of unordered pairs in common splits. With $\mu=\mathbb E J$, the right Riemann sum for the probability of a pair at distance $d$ lies between $1/(Hd)$ and $1/(Hd)+1/H^2$. Summing gives, for $b\ge1$,
$$
 \frac{b}{H}(\log b-1)\le\mu\le
 \frac{b}{H}(1+\log b)+\frac{b^2}{2H^2}.
$$
For $b\le H$ the second factorial moment satisfies
$$
 \mathbb E[J(J-1)]\le C\,\frac{b^2}{H^2}(1+\log b)^2.
$$
To verify this, first consider distinct pairs with all four endpoints different, at respective distances $d,e$. For the first pair retain only the even interior positions and for the second only the odd interior positions, deleting all four endpoints from these tests. The two weakened tests now depend on disjoint sets of independent letters. Each retained set has size $s$ with $s+1$ at least a constant times the corresponding distance, including distances up to eight. The upper Riemann estimate for this weakened test is $1/(H(s+1))+1/H^2$. Summing the product over the two endpoint pairs costs at most $C[(b/H)(1+\log b)+b^2/H^2]^2$. For pairs sharing an endpoint all three levels agree. If the outer span is $d\ge2$, the other $d-2$ interior levels must be at least the common value. The probability is at most $1/(H^2(d-1))+1/H^3$. There are at most $6bd$ ordered choices for that span, yielding $O(b^2/H^2+b^3/H^3)$. This proves the bound.

The special value $w_2=2/3$ determines the exponent. When $J=0$ the weight is one; when $J\ge1$ it is at most $2/3$. Conversely $1-w_r\le\binom r2/3$ (check $r=0,1,2$ directly, and $\binom r2\ge3$ afterwards). The product inequality $1-\prod w_r\le\sum(1-w_r)$ and the first two inclusion-exclusion bounds imply
$$
 1-\mu/3\ \le\ \mathbb E W\ \le\
 1-\mu/3+\mathbb E[J(J-1)]/6.
$$

## Upper bound by deterministic blocks

Take full consecutive blocks of $b=\lfloor H/(\log n)^3\rfloor$ gaps and ignore a possible final incomplete block. The weight of the whole word is at most the product of the weights in the full blocks. Restricting attention to one block can only reduce the number of preceding gaps in each common split, and every omitted gap has factor at most one. The block weights are independent. Put $M=\lfloor N/b\rfloor$. Using $\log x\le x-1$ and the short-interval estimates,
$$
 \log\mathbb E W\le
 -\frac{Mb}{3H}(\log b-1)
 +O\!\left(M\,\frac{b^2}{H^2}(1+\log b)^2\right)
 =-\frac{N}{3H}\log n+O(\log\log n).
$$
Here $\log b=\log n-3\log\log n+O(1)$ and the discarded block has $O((\log n)^{-3})$ times $H$ gaps.

## Lower bound by exposing the earliest levels

Take $K=\lceil(\log n)^4\rceil$ and mark each gap whose level is at most $K$. Conditional on the set of marks, their levels are independent uniform on $[K]$, and the unmarked intervals are independent uniform words on $H'=H-K$ levels after translation. The weight factors **exactly** into the weight of the marked subword and the weights of the unmarked intervals. For a marked gap, deleting higher unmarked values leaves its common-split tests unchanged. For unmarked gaps a mark strictly separates the splits on its two sides.

With probability $1-o(1)$ the mark count $r$ is $O(K)$ and the longest unmarked interval has at most $4H\log n/K+1$ gaps. The first claim follows from the binomial mean $NK/H\asymp K$ and variance at most the mean. For the second, use a union bound over at most $n$ starting positions and $(1-K/H)^s\le e^{-Ks/H}$.

Conditional on any such mark set, the expected weight of the marked word is at least $\exp(-O(\log\log n))$. Indeed $-\log w_r\le\binom r2\log(3/2)$, so Jensen and the upper bound for $\mu$, now at $r$ gaps on $K$ levels, give this claim; empty words have weight one. For the unmarked blocks denote their lengths by $b_i$ and the corresponding pair means by $\mu_i$, discarding zero lengths. Uniformly on the same event,
$$
 \max_i\mu_i=O((\log n)^{-2}),\qquad
 \sum_i\mu_i\le\frac{N}{H'}(1+\log n)+O(1)
             =\frac NH\log n+O(1).
$$
For the quadratic contribution use $\sum_i b_i^2\le N\max_i b_i$; replacing $H'$ by $H$ here costs $O(K\log n/n)=o(1)$. Hence $\sum_i\mu_i^2=O(1/\log n)$. The lower short-interval inequality on every block gives
$$
 \sum_i\log\mathbb E W_i\ge\sum_i\log(1-\mu_i/3)
 \ge -\frac{N}{3H}\log n-O(1).
$$
Multiplying the conditional estimates and integrating over the good mark sets yields the desired matching lower bound. Finally Stirling's formula and $(n-1)\log(1+s/n)=O_s(1)$ give the stated diagonal normalization. The factor $1/3$ comes from the first departure from binary branching, a loss of $1-2/3$ at a two-gap split.
