# A uniform bound for failed squarefree-multiplier tests

For a fixed sign let $F(N,K)$ count the integers $1\le n\le N$ for which every $kn\pm1$ with $1\le k\le K$ fails to be squarefree. There is an absolute $C>0$ such that for every sufficiently large integer $L$, every $N\ge L$ and either sign,
$$
 \frac{F(N,2L)}{N}\le
 \frac{32768}{L(\log L)^2}+C N^{-12/25}.
$$
This strengthens the tail estimate used for Aidan Markey’s common-mean problem and gives an elementary proof of the averaged-failure input in its Lean reduction. [A399381](https://oeis.org/A399381) · [A399382](https://oeis.org/A399382) · [Earlier proof](https://github.com/Mapika/open-math-agents/tree/78f1e96f9a9384b319057341fe886be71254de62/research/squarefree-multiplier-means)

Take $T=\lfloor L\log L/64\rfloor$. For fixed $n\ge1$, the indices in $L<k\le2L$ obstructed by $p^2$ lie in at most one residue class modulo $p^2$. Their number is at most $L/p^2+1$. Since $1/4+\sum_{r\ge3}(1/(r-1)-1/r)=3/4$, summing over primes $p\le T$ covers at most $3L/4+\pi(T)$ indices. Chebyshev’s upper bound gives $\pi(T)\le L/8$ for large $L$. Every $n$ counted by $F(N,2L)$ therefore provides at least $L/8$ incidences $(k,p)$ with $p>T$ and $p^2\mid kn\pm1$.

For $T<p\le\sqrt N$, fix $p,k$. There are at most $N/p^2+1\le2N/p^2$ admissible $n$. Summing over the $L$ possible multipliers bounds the contribution by $2LN\sum_{p>T}p^{-2}$. Chebyshev’s upper bound gives $\pi(2u)\le8u/\log u$ for all large $u$. Summing over $(2^jT,2^{j+1}T]$ gives $\sum_{p>T}p^{-2}\le16/(T\log T)$. For large $L$ we have $T\ge L$ and $T\ge L\log L/128$. Dividing by $LN/8$ gives the first term in the stated inequality.

For $p>\sqrt N$, group incidences by the positive quotient $j=(kn\pm1)/p^2$. Each $j\le(2LN+1)/p^2$ fixes the product $m=kn$. At most $\tau(m)$ pairs $(k,n)$ have that product. For a fixed positive integer $s$, writing $e=sa+b$ with $0\le b<s$ gives $e+1\le s(a+1)\le s2^a$. Consequently $(e+1)^s\le s^s p^e$ for every prime $p$. When $p\ge2^s$, the sharper $(e+1)^s\le (2^s)^e\le p^e$ follows from $e+1\le2^e$. Multiplying over prime powers gives $\tau(m)^s\le(s^s)^{2^s}m$. With $s=100$ and $m\le2LN\le2N^2$, this implies $\tau(m)\le B N^{1/50}$ for an absolute $B$. Finally $\sum_{p>\sqrt N}p^{-2}\le1/\lfloor\sqrt N\rfloor\le2/\sqrt N$. Since $2LN+1\le3LN$, division by $LN/8$ gives $48B N^{-12/25}$.

For a cutoff $K\le N^{23/50}$, each $t=2L$ or $2L+1$ with $L$ sufficiently large contributes at most $F(N,2L)/N$ to the normalized number of failed prefixes. For prefixes $t\ge A$, each $L\ge\lfloor A/2\rfloor$ occurs at most twice. Summing the first term over those $L$ gives a tail tending to zero as $A\to\infty$. The sum of the second term up to the cutoff is $O(N^{-1/50})$. This proves the precise averaged-failure hypothesis for both signs, independently of the pointwise least-squarefree-number theorem.
