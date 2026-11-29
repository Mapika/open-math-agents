# The asymptotic minimum in Honaker's triangle problem

Let $H(n)$ be the least common sum of $n$ disjoint rows of distinct positive integers with respective sizes $1,2,\ldots,n$. Let $t(j)=j(j+1)/2$, and define
$$
 L(n)=\max_{1\le m\le n}\left\lceil\frac{t(m(2n-m+1)/2)}m\right\rceil,\qquad L(0)=0 .
$$
The $m$ longest rows use $m(2n-m+1)/2$ distinct positive integers, so $L(n)\le H(n)$. This is Mike Keith's lower bound. Including $m=1$ does not affect the maximum for $n\ge2$, since $t(2n-1)/2\ge t(n)$ there. Honaker's conjecture asks whether $H(n)=L(n)$ exactly. [Triangle problem, A047837](https://oeis.org/A047837) · [Keith's lower bound, A047873](https://oeis.org/A047873)

**Theorem.** For $n\ge2$,
$$
 L(n)\le H(n)\le L(n-2)+ (n-2)(n-1)+5n.
$$
In particular $H(n)=\frac4{27}n^3+O(n^2)$ and $H(n)/L(n)\to1$. The lower coefficient $4/27$ was previously obtained by optimizing the number of longest rows. [Discussion and earlier lower bound](https://puzzling.stackexchange.com/questions/110345/adding-rows-of-blanks)

**Balancing consecutive labels.** Given positive group sizes $s_1,\ldots,s_b$ with total $M$, partition $[1,M]$ into groups of these sizes. Write $w_i$ for their sums and set
$$
 F=\max_{\varnothing\ne I\subseteq[1,b]}\frac{t(\sum_{i\in I}s_i)}{|I|}.
$$
There exists a partition with $\max_i w_i\le F+b-1$. To construct one, interchange adjacent numerical labels in different groups whenever it decreases $\sum_i w_i^2$. This terminates because this potential is a nonnegative integer. In a terminal partition draw an arc $i\to j$ if $i$ owns some $u\ge2$ and $j$ owns $u-1$. Every such arc satisfies $w_j\ge w_i-1$: if the difference were at least two, swapping the labels would strictly decrease the potential.

Start at a group of maximum sum $W$ and let $I$ be the reachable groups. A shortest path has at most $|I|-1$ arcs, so every group in $I$ has sum at least $W-(|I|-1)$. The union of their labels is closed under taking positive predecessors and hence is exactly $[1,\sum_{i\in I}s_i]$. Its total divided by $|I|$ is at most $F$. This proves the bound. For group sizes $1,2,\ldots,b$ the maximum for each $|I|$ uses the largest groups, so $F\le L(b)$.

**Making the row sums equal.** Write $b=n-2$ and $M=t(b)$. Use the construction to place $1,\ldots,M$ in the first $i-2$ slots of each row $i\ge3$. Row 2 starts empty. All resulting partial sums are at most $L(b)+n$, including for $b=0$. Take the common sum $Q=L(b)+2M+5n$. In every row other than row 1 the deficit $d$ is at least $2M+4n$. The integers strictly greater than $M$ contain at least $2n-1$ disjoint unordered pairs $\{v,d-v\}$ with $v<d-v$: take $v=M+1,\ldots,M+2n-1$. Since $v<d/2$, these pairs share no entries. When filling any row, at most $2(n-2)$ previously used large labels can rule out pairs. Choose a surviving pair. Both members are strictly below $Q$, since $d\le Q$ and both members are positive. Finally put $Q$ in row 1. This constructs all rows and proves the upper bound.

**Evaluating the leading term.** With $u=2n+1$, the real expression under the ceiling equals $m(u-m)^2/8+(u-m)/4$. The cubic has maximum $u^3/54$ at $m=u/3$ on $[1,n]$ for $n\ge1$, up to the endpoint convention at $n=1$. Rounding $u/3$ to the nearest allowed integer costs $O(n)$ in the cubic, and the linear term is itself $O(n)$. Hence $L(n)=(2n+1)^3/54+O(n)$, giving the claimed asymptotic for the actual optimum. The additive pointwise gap remains open.
