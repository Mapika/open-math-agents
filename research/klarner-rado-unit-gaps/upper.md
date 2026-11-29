# An upper bound for the lower rank slope

Use $S,K,U,a$ as in the preceding note. Let $\delta$ be the unique positive real root of $2^{-\delta}+3^{-\delta}=1$, whose existence and uniqueness follow from continuity and strict decrease from 2 to 0. Then
$$
\liminf_{j\to\infty}\frac{a(j)}j\le 6^\delta .
$$
In particular, if the slope proposed by Cloitre exists, the two bounds give $4.1\le c\le6^\delta$ (numerically $6^\delta\approx4.10292548$). The two inequalities concern opposite limiting extrema. [OEIS A073942](https://oeis.org/A073942)

Every $m\in S$ produces the unit gap with endpoints $6m+3,6m+4$, so $U(6Y+4)\ge K(Y)$. Both counts tend to infinity. Suppose that $d>6^\delta$ and $a(j)\ge d j$ for all sufficiently large $j$. The last gap at or before $X$ has rank $a(U(X))\le K(X)$ whenever $U(X)>0$. Consequently $K(6Y+4)\ge d K(Y)$ for all sufficiently large integers $Y$. Fix such a $Y\ge1$. Iteration at $X_0=Y$, $X_{k+1}=6X_k+4$ gives $K(X_k)\ge d^k K(Y)$ and $X_k=6^k(Y+4/5)-4/5$.

Choose $s>\delta$ so close to $\delta$ that $6^s<d$. For a word of slope $A$, its value at 1 is at least $A$. Thus each word contributing a value at most $X\ge1$ contributes at most $(X/A)^s$ to the upper count. Summing over all words of every length, including the empty word, gives
$$
K(X)\le X^s\sum_{l\ge0}(2^{-s}+3^{-s})^l
     =\frac{X^s}{1-2^{-s}-3^{-s}}.
$$
All words are included; coinciding values only increase this upper bound. At $X_k$ it contradicts $d^kK(Y)\le K(X_k)$ because $d>6^s$. Thus for every $d>6^\delta$ there are infinitely many $j$ with $a(j)<dj$, proving the claim. This geometric-series argument is the classical affine-orbit upper bound in this special case. [Shamazov and Talambutsa](https://arxiv.org/abs/2507.06875)
