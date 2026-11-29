# Sharp power costs for finite additive two-bases

Fix $p>0$. For finite sets $S$ of positive integers covering $1,\ldots,n$ by at most two summands, let $A_p(n)$ be the least value of $\sum_{s\in S}s^p$. The same estimate holds whether the two summands must be distinct or may coincide. Write
$$
\lambda=\frac{p+1}{p+2},\qquad
\theta=(p+1)\lambda,\qquad
\delta=\frac{p}{(p+1)(p+2)}.
$$
Then
$$
A_p(n)=\frac{p+2}{(p+1)^{1+\lambda}}n^{\theta}
       +O_p(n^{\theta-\delta}).
$$
At $p=1$ this gives David Bevan's conjecture. At $p=2$ the leading term is $(4/3^{7/4})n^{9/4}$. For distinct summands this sharpens the $O(n^{9/4})$ upper bound in Lemma 3.1 of Bandeira, Ferber and Kwan, whose construction follows Rohrbach. Both summand conventions have the same leading term because the radix upper bound always uses distinct denominations, while the lower bound permits repetition. [Bevan’s conjecture](https://oeis.org/A165885) · [Bandeira, Ferber and Kwan, §3.1](https://mkwn.github.io/RLOP.pdf)

Let $d$ be within one of $(p+1)^{-1/(p+2)}n^\lambda$, and positive for large $n$. Use the denominations $1,\ldots,d-1$ and $d,2d,\ldots,\lfloor n/d\rfloor d$. Quotient and remainder give coverage. For $z\ge1$, integration bounds the sum of $p$th powers through $\lfloor z\rfloor$ by $z^{p+1}/(p+1)+O_p(z^p)$, with the corresponding two-sided estimate. Thus the weight is
$$
\frac{d^{p+1}}{p+1}+\frac{n^{p+1}}{(p+1)d}+O_p(d^p+n^p).
$$
Rounding the displayed choice of $d$ changes the main expression by $O_p(n^{p\lambda})$, by the mean value theorem on an interval of length one. Substitution gives the claimed leading term, with an upper error $O_p(n^p)$. Here $\theta-p=1/(p+2)>\delta$.

Take an optimal basis, which exists since denominations above $n$ may be removed without affecting coverage. Denote its weight by $A$. Let $h=\lceil n^{1-\delta}\rceil$, and split the basis at $h$. Write $r$ and $b$ for the numbers of small and large denominations, and $W$ for the total $p$th-power cost of the large ones. Integral comparison and positivity give
$$
A\ge r^{p+1}/(p+1)+W,\qquad b h^p\le A.
$$
Let $m=\max(0,n-2h)$ and give target $j>2h$ charge $(j-2h)^p$. If a chosen representation has a single large denomination $y$ and a small one or zero, its charge is at most $y^p$, with at most $r+1$ targets per $y$. For two large denominations count all ordered pairs and use $(y+z)^p\le c_p(y^p+z^p)$, where $c_p=\max(1,2^{p-1})$. The inequality follows from concavity and subadditivity for $p\le1$, or from Jensen's inequality for $p\ge1$. Hence, on putting $t=r+1+2c_p b$,
$$
\frac{m^{p+1}}{p+1}\le \sum_{i=1}^m i^p\le tW .
$$

The upper estimate gives $A=O_p(n^\theta)$. It follows that $r=O_p(n^\lambda)$ and $b=O_p(n^{\theta-p(1-\delta)})=O_p(n^{\lambda-\delta})$. In particular $t=O_p(n^\lambda)$ and $t^{p+1}-r^{p+1}=O_p(n^{p\lambda+\lambda-\delta})$ by the mean value theorem. Thus
$$
A\ge \frac{1}{p+1}\left(t^{p+1}+\frac{m^{p+1}}t\right)-O_p(n^{\theta-\delta}).
$$
For $m>0$ the positive real minimum of the main expression is attained at $t=(p+1)^{-1/(p+2)}m^\lambda$, yielding $(p+2)(p+1)^{-1-\lambda}m^\theta$. Since $m=n-O_p(n^{1-\delta})$, replacing $m$ by $n$ costs $O_p(n^{\theta-\delta})$. This gives the asserted lower bound.
