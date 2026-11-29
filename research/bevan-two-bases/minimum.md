# Minimum total denomination of an additive basis of order two

Let $a(n)$ be the minimum of $\sum_{s\in S}s$ over finite sets of positive denominations such that every integer from 1 to $n$ is one denomination or the sum of two. A denomination may be used twice. David Bevan conjectured the leading term below in 2009 from a radix construction. Martin Fuller subsequently improved some finite upper bounds. We prove
$$
a(n)=\frac34\,2^{1/3}n^{4/3}+O(n^{7/6}).
$$
[Bevan’s conjecture and Fuller’s bounds](https://oeis.org/A165885) · [Registered statement](https://github.com/lefttosolve2/open-math-agents/pull/74949)

For the upper bound choose an integer $d=2^{-1/3}n^{2/3}+O(1)$, positive for large $n$, and put $q=\lfloor n/d\rfloor$. Use $1,\ldots,d-1$ and $d,2d,\ldots,qd$. Quotient and remainder give a representation even if one part is zero. The weight is bounded by
$$
\frac{d(d-1)}2+\frac{d q(q+1)}2
\le\frac{d^2}2+\frac{n^2}{2d}+\frac n2
=\frac34\,2^{1/3}n^{4/3}+O(n).
$$
This is Bevan's upper-bound construction. The analogous use of a radix to bound the sum of *squares* in finite additive bases appears in Lemma 3.1 of [Bandeira, Ferber and Kwan](https://mkwn.github.io/RLOP.pdf). The minimum-cardinality problem on the same interval has a different scale. [Fried](https://acta.bibl.u-szeged.hu/38637/1/math_052_fasc_003_004.pdf)

For the lower bound take an optimal set with weight $A=a(n)$. Such a set exists since $\{1,\ldots,n\}$ works and the possible weights are nonnegative integers. Given a positive integer threshold $h$, write $r$ for the number of small denominations (at most $h$), $b$ for the number of large denominations, and $W$ for their total weight, counting only the large denominations. We have
$$
r(r+1)/2+W\le A,\qquad hb\le A.
$$
The first inequality uses the fact that the $i$th smallest positive integer in a set is at least $i$.

Let $m=\max(0,n-2h)$. Charge each target $j>2h$ exactly $j-2h$. It cannot be the sum of two small denominations. If its chosen representation has one large denomination $y$ and a small denomination or zero, its charge is at most $y$. For each fixed $y$ there are at most $r+1$ such targets. If its representation uses two large denominations $y,z$, its charge is at most $y+z$. Taking every ordered pair, including $y=z$, gives total charge at most $2bW$ for this case. Thus, putting $t=r+1+2b$,
$$
m(m+1)/2\le tW.
$$
The argument allows overlaps between the possibilities because each target uses one representation and all upper bounds are nonnegative.

Take $h=\lceil n^{5/6}\rceil$. The upper bound gives $A=O(n^{4/3})$, so $r=O(n^{2/3})$, $b=O(n^{1/2})$, $t=O(n^{2/3})$ and $t^2-r^2=O(n^{7/6})$. It follows that
$$
A\ge \frac{t^2}{2}+\frac{m^2}{2t}-O(n^{7/6})
\ge \frac34\,2^{1/3}m^{4/3}-O(n^{7/6}).
$$
The last inequality is AM–GM on $t^2/2$, $m^2/(4t)$ and $m^2/(4t)$. Finally $n^{4/3}-m^{4/3}=O(n^{1/3}h)=O(n^{7/6})$ by the mean value theorem. This proves the claimed estimate.
