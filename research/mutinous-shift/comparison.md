# The count compared with the largest-prime-factor cutoff

For $N\ge2$ write $P(N)$ for its largest prime factor. Let $B(X)$ count the integers $2\le N\le X$ with $P(N)\le\sqrt N$. Let $T(X)$ count those $N\le X$ which are mutinous and whose prime-factor successor shift is also mutinous. Then, with natural logarithms,
$$
 B(X)-T(X)\sim \frac{9}{2}\frac{X^{2/3}}{\log X}.
$$
The comparison uses the counting function $B(X)$ itself. David Radcliffe previously gave the limiting density $\log 2$ for the antimutinous integers, and Harry Richman identified their form $cp^k$ with $1\le c<p$. [A027855](https://oeis.org/A027855) · [Complement of the largest-prime-factor cutoff](https://oeis.org/A064052)

Let $M(X)$ count all mutinous integers through $X$. Each has the form $p^kc$ with $c>p$, so $p^2<N$. Among the integers counted by $B(X)$, every antimutinous integer has a unique representation $p^kc$ with $1\le c<p$ and $k\ge2$. Conversely every number in the latter form is included in $B(X)-M(X)$: the factors of $c$ are smaller than $p$, and $p$ appears exactly $k$ times. Equality $c=p$ cannot occur after removing the entire $p$-power. Hence
$$
 B(X)-M(X)=\sum_{k\ge2}\sum_{p^k\le X}
 \min\{p-1,\lfloor X/p^k\rfloor\}.
$$

The $k=2$ contribution, split at $Y=X^{1/3}$, is
$$
 \sum_{p\le Y}(p-1)+\sum_{Y<p\le\sqrt X}\lfloor X/p^2\rfloor.
$$
The prime number theorem and partial summation give $\sum_{p\le Y}p\sim Y^2/(2\log Y)$ and $\sum_{p>Y}p^{-2}\sim1/(Y\log Y)$. The omitted reciprocal-square tail above $\sqrt X$, multiplied by $X$, is $O(\sqrt X)$ even when summed over all integers. Floors introduce another $O(\sqrt X)$. Therefore these two terms contribute constants $3/2$ and $3$ on the scale $X^{2/3}/\log X$.

For each $k\ge3$, the sum is at most
$$
 \sum_{j\le X^{1/4}}j+X\sum_{j>X^{1/4}}j^{-3}=O(\sqrt X).
$$
Only $O(\log X)$ exponents occur. Finally $M(X)-T(X)$ counts the exceptional full inputs to Corneth's conjecture. Its [unconditional bound](exceptional.md) is $O_\varepsilon(X^{57/200+\varepsilon})$, which is negligible here for any sufficiently small positive $\varepsilon$. This proves the comparison.
