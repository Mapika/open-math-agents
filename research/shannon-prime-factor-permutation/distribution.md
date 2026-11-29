# How fast the two Shannon permutations grow

For either of Scott Shannon’s candidate-dependent lookback rules, fix any $C>0$. Among the first $N$ terms, the fraction whose value is at most $CN$ tends to zero. In particular, however steep a line $y=Cn$ one draws through the origin, the fraction of plotted terms on or below that line tends to zero. The original plots show apparent upper slopes around 1.59 for A356850 and 1.22 for A356903. [A356850](https://oeis.org/A356850) · [A356903](https://oeis.org/A356903) · [Lean proof of the counting theorem](LinearScale.lean)

Write $A(N,C)=\#\{1\le n\le N:a(n)\le CN\}$. Choose a fixed bound $y$, and let $P$ be the product of all primes up to $y$. The preceding [sequence proof](permutation.md) shows that for each fixed prime $p$ the indices with $p\mid a(n)$ have density zero. Thus only $o_y(N)$ terms of the prefix share a prime factor with $P$.

The other terms counted by $A(N,C)$ are distinct and coprime to $P$. Every full block of $P$ integers contains $\varphi(P)$ reduced residues, so there are at most $(CN/P+1)\varphi(P)$ possible values. Consequently
$$\limsup_{N\to\infty} A(N,C)/N\le C\varphi(P)/P.$$
Euler’s product gives $P/\varphi(P)=\prod_{p\le y}(1-1/p)^{-1}\ge\sum_{j\le y}1/j$, since the product expansion includes every positive integer through $y$. The harmonic sum diverges. Letting $y$ grow after taking the upper limit in $N$ proves the claim. This is the usual finite primorial sieve, applied to the values of an injective sequence. [Primorial residue count](https://maths.ucd.ie/~plynch/Publications/Prime-Sieve.pdf)

There are three consequences.

* **Both the permutation and its inverse grow faster than a linear function in density.** For the inverse $b$, the number of $m\le N$ with $b(m)\le CN$ equals the number of $n\le CN$ with $a(n)\le N$. For integer $C\ge1$ this is at most $A(CN,1)=o(N)$. Increasing $C$ to an integer covers every positive real slope. The forward assertion follows because $a(n)\le Cn$ with $n\le N$ implies $a(n)\le CN$.
* **There are arbitrarily deep downward excursions.** Choose an increasing sequence of $m$ for which $b(m)/m$ tends to infinity. At $n=b(m)$ one has $a(n)/n=m/b(m)\to0$. Thus the ordinary lower limit of $a(n)/n$ is zero while the ordinary upper limit is infinite.
* **The fixed points have density zero.** Every $n$ with $a(n)=n$ lies on the line of slope one. Their finiteness remains unresolved.
