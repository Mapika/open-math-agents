# A positive leading constant for diagonal iterated exponential coefficients

Use the [gap-word encoding](https://github.com/Mapika/open-math-agents/blob/854dd8499ed85b79ed2fbc9f07aaf339313cc901/research/bell-level-ratio/levels.md) of $B(n,H)=n![x^n](e^x-1)^{\circ H}$, where the power denotes functional iteration of $x\mapsto e^x-1$. Put $Z(N,H)=\mathbb E_H W$ for a uniform word of $N$ gaps, so $B(N+1,H)=(N+1)!(H/2)^N Z(N,H)$. For every fixed $\lambda>0$ there is $0<C(\lambda)<\infty$ such that, for $N=\lambda H+O(1)$,
$$
 H^{\lambda/3} Z(N,H)= C(\lambda)(1+O(H^{-1/7})).
$$
Constants in the error can be taken uniformly for $\lambda$ in a fixed compact subinterval of $(0,\infty)$ and a fixed bound on $|N-\lambda H|$.

Consequently there is a **single** $c_*=\sqrt{2\pi}\,C(1)>0$ such that, for every fixed integer $s$,
$$
 B(n,n+s)\sim e^s c_*\,\frac{n^{2n-5/6}}{2^{n-1}e^n}.
$$
Thus both absolute equivalents proposed by Kotěšovec have positive limiting constants, whose ratio is $e$. This result gives existence and a convergent approximation for the constant. It leaves the narrow numerical interval for the constant in the registered A261280 statement to be certified. [A139383](https://oeis.org/A139383) · [A261280 and its decimal condition](https://github.com/lefttosolve2/open-math-agents/blob/main/statements/oeis-a261280.lean)

There is also a branching-process interpretation. For a critical Poisson(1) Galton–Watson process started from one ancestor, the coefficient count is the factorial moment of order n at generation H. Nagaev and Vakhtel's local Cramér expansion for terminal populations of size $k=o(H^2)$ contains a correction coefficient that specializes to 1/3 for Poisson offspring. Here the order of the factorial moment itself grows in proportion to H. [Nagaev and Vakhtel, Theorem 1](https://doi.org/10.4213/dm183)

## A comparison common to two heights

For $K\asymp H^{1/3}$ define
$$
 P(K,\lambda)=\sum_{r\ge0}e^{-\lambda K}\frac{(\lambda K)^r}{r!}Z(r,K).
$$
We prove
$$
 H^{\lambda/3}Z(N,H)=K^{\lambda/3}P(K,\lambda)\,(1+O(H^{-1/7})). \tag{1}
$$
The right side uses only $\lambda$ and the chosen integer $K$. All bounds below allow fixed comparison constants in $K\asymp H^{1/3}$.

Independently mark each gap whose level belongs to $[K]$, with probability $p=K/H$. Conditional on the mark set, the expected weight factors into $Z(r,K)$ for its $r$ marks and a product over unmarked gap blocks of lengths $b_i$ on $H'=H-K$ levels. For a block let $\mu(b)$ be the expected number of equal-level gap pairs belonging to one split at that alphabet size. The [short-block factorial moment bounds](https://github.com/Mapika/open-math-agents/blob/9112b88e067a1c34c30c36da0870ec3dcaebc69d/research/bell-level-ratio/exponent.md) show for $b\le H'$ and $(b/H')(1+\log(b+1))$ sufficiently small that
$$
 \log Z(b,H')=-\mu(b)/3+O((b/H')^2(1+\log(b+1))^2).
$$
Set $\mu(0)=0$. For all $0\le b\le N$ one also has $\mu(b)\le (b/H')(1+\log(b+1))+b^2/(2H'^2)$.

Let $S=\sum_i \mu(b_i)$. Its unconditional expectation counts common-split pairs whose level is strictly larger than $K$. At distance $d$ and common level $j+1$ the probability is $H^{-2}(1-j/H)^{d-1}$. Summing the geometric series and its finite endpoint correction gives
$$
 \mathbb E S
 =\sum_{j=K}^{H-1}\left\{\frac{N}{Hj}
       -\frac{1-(1-j/H)^N}{j^2}\right\}
 =\lambda\log(H/K)+O(1/K+\log H/H).
$$
In particular there is no constant-order endpoint term at these heights.

## Concentration over mark sets

For every fixed $D>0$, outside a set of probability $O_D(H^{-D})$,
$$
 \max b_i=O_D(H\log H/K),\qquad
 |S-\mathbb E S|=O_D((\log H)^3/\sqrt K). \tag{2}
$$
Here are details accommodating the random stopping point. Generate the marked positions by independent geometric counts $G_1,G_2,\ldots$ of failures before a success with success probability $p$, then stop after $N$ trials. If $R$ successes occurred, the full block lengths are $G_1,\ldots,G_R$ and the terminal incomplete length is at most $G_{R+1}$. By the binomial Chernoff bound, $|R-\lfloor Np\rfloor|\le C_D\sqrt K\log H$ except with probability $O_D(H^{-D})$. With the same probability guarantee, the first $C K$ geometric variables are all at most $L=C_D H\log H/K$ for fixed $C$ sufficiently large, by their geometric tail. Take integer cutoffs by rounding upwards. Define independent $X_j=\mu(\min(G_j,\lceil L\rceil))$, each bounded by $O_D((\log H)^2/K)$. Hoeffding's inequality on the deterministic first $\lfloor Np\rfloor$ terms bounds their deviation from their mean by $O_D((\log H)^3/\sqrt K)$ with the stated probability. On the preceding two good events this sum differs from $S$ by at most the same order, using the number of excess or missing terms and the last block. No conditioning at the stopping time was used for Hoeffding. Finally, $S=O(\log H)$ deterministically by the all-block upper bound and $\sum b_i\le N$. The truncated deterministic-length sum is always $O_D((\log H)^2)$. Taking expectations replaces its mean by $\mathbb E S$ at the same precision and proves (2). [Hoeffding's inequality](https://doi.org/10.1080/01621459.1963.10500830)

On these mark sets, the sum of the errors in the block logarithms is $O_D((\log H)^3/K)$ since $\sum b_i^2\le N\max b_i$. Consequently the expected bottom weight, conditional on the set, is
$$
 (K/H)^{\lambda/3}\big(1+O_D((\log H)^3/\sqrt K)\big).
$$
The exceptional sets remain negligible **relative** to the expected weight. Indeed $R\le C K$ with probability tending to one, and the Jensen bound of the adjacent-height proof gives $Z(r,K)\ge K^{-C'}$ for $0\le r\le CK$, with a constant independent of $H$. Thus the product of the proposed bottom factor and $\mathbb E[Z(R,K)]$ is bounded below by a negative fixed power of $H$. All weights are at most one, so choose $D$ larger than that power plus two. We obtain
$$
 Z(N,H)=(K/H)^{\lambda/3}\mathbb E[Z(R,K)]
             (1+O((\log H)^3/\sqrt K)).
$$

The binomial law of $R$ can now be replaced by the Poisson law in $P(K,\lambda)$ with relative error $O(K^2/H)$. To check this, let $\theta=Np$. On $r\le CK$ the logarithm of the ratio of the binomial mass to the Poisson$(\theta)$ mass equals
$$
 \sum_{i=0}^{r-1}\log(1-i/N)+(N-r)\log(1-p)+Np
 =O(K^2/H).
$$
Replacing $\theta$ by $\lambda K$ costs $O(K/H)$ in that logarithm since $N=\lambda H+O(1)$ and $r=O(K)$. Both tails past $CK$ have probability $O(e^{-cK})$ for sufficiently large fixed $C$, and the Poisson-weighted mean has the same polynomial lower bound by Jensen on $r\le CK$. This proves (1), because $(\log H)^3/\sqrt K+K^2/H=O(H^{-1/7})$.

## The limit and the original two constants

For $L\le H_1,H_2\le2L$ take the **same** $K=\lfloor L^{1/3}\rfloor$. Formula (1) shows that the logarithms of the two normalized mean weights differ by $O(L^{-1/7})$. Apply this to successive dyadic heights with $N=\lfloor\lambda H\rfloor$. The errors form a summable geometric series, so these logs converge to a finite real number. Comparing any intermediate height and any allowed offset to a dyadic height shows convergence to the same number with error $O(H^{-1/7})$. Exponentiation proves the theorem. It also gives
$$
 C(\lambda)=\lim_{K\to\infty} K^{\lambda/3} P(K,\lambda)
$$
by taking $H=K^3$ in (1). For the OEIS diagonal use $\lambda=1$, $N=n-1$ and $H=n+s$, and then Stirling's formula.
