# Compression of omitted arcs for Harrary's connected endomaps

Let $h:[n]\to[n]$ have no fixed points. In row $i$, allow every successor except $i$ and $h(i)$. Write $N(h)$ for the number of allowed maps with connected underlying graph. These are exactly the graphs in Yali Harrary’s conjecture $T(n,n-2)=(n-2)A000435(n-1)$. Andrew Howroyd's lower bound is attained by taking a complete loopless $n-1$-vertex graph and one vertex with no incoming arcs and $n-2$ successors. [A359628](https://oeis.org/A359628) · [A000435](https://oeis.org/A000435) · [Formal statement](https://github.com/lefttosolve2/open-math-agents/pull/59829)

**Compression theorem.** Suppose either $h(a)=h(b)$ for distinct $a,b$, or $h(a)=b,h(b)=a$. For every $i\notin\{a,b\}$ with $h(i)\in\{a,b\}$, replace $h(i)$ by $a$, leaving every other row unchanged. The resulting count is at least $N(h)$. The same holds when all those omitted destinations become $b$.

To prove this, expose an allowed map on the vertices outside $a,b$, first recording for each row whether its successor is outside or inside the pair. In the former case also record its exact successor. The available records and multiplicities are identical before and after the change. A row recorded as entering the pair has either its choice forced, or has both choices. Conditional on this record, the unconstrained choices are independent fair coin flips. Following the recorded arrows from an outside vertex ends at an unchanged directed cycle or at a row about to enter the pair. The latter rows are roots of disjoint trees, and each entire tree is assigned the same destination $a$ or $b$ by its root. This reduces connectivity to the final two choices in rows $a,b$.

Their common set $D$ of available outside destinations consists of all outside vertices in the mutual case, and all except $h(a)=h(b)$ in the equal-successor case. In the latter case both rows also allow the other member of the pair. Let $\delta=0,1$ respectively and $d=|D|+\delta=n-2$. If there are two or more unchanged cycles, no completion is connected. If there is one, put $Z$ equal to the number of elements of $D$ in its basin, and put $X,Y$ equal to the counts of the remaining elements of $D$ whose trees route to $a,b$, respectively. The number of connected completions is
$$
Z^2+Z(X+\delta)+Z(Y+\delta)=Z(d+\delta).
$$
Both final rows must reach the cycle. They may go directly, or one row may go directly and the other via the first. Thus the count is independent of tree destinations. This formula includes a zero-size basin in $D$.

When no cycle is present, $X+Y=|D|$. Among the $d^2$ choices for the final rows, exactly $XY$ keep $a,b$ in two different components: each must go to its own basin. Either permitted direct edge between the two vertices joins them. Write $w_i$ for the number of elements of $D$ in the tree ending at root $i$. Then
$$
XY=\sum_{i<j} w_iw_j [i,j\text{ choose different destinations}].
$$
Whenever at least one root in a pair makes a fair choice, the discrepancy probability is $1/2$ before and after compression. For two forced roots the probability after compression is zero. Taking expectations and restoring the total number of choices proves the theorem.

**Normal form.** Choose a maximizing $h$ with maximal $\sum_v |h^{-1}(v)|^2$. If two vertices with the same successor both receive omitted arcs, the theorem concentrates their incoming arcs and strictly increases this sum. Neither of the pair can receive its own outgoing omitted arc or its partner's in this case. Consequently $h$ restricts to an injection of its image into itself. The image is finite, so it consists of disjoint directed cycles. Every other vertex feeds directly into one of these cycles. If both vertices of a two-cycle have pendant leaves, concentrating them also strictly increases the sum of squares, since each already has precisely one incoming cycle arc. Thus at least one maximizer has only cycles with direct leaves, with leaves concentrated at one endpoint of each two-cycle. This leaves an unrestricted family of smaller extremal problems; a cycle of length three or more is still allowed.

**Exact two-target theorem.** Let $m=n-2$, suppose the image of $h$ consists of two vertices and let $s,m-s$ count the leaves omitting them. They form a mutual pair. Relative to the known one-sided construction the deficit is exactly
$$
s(m-s)H_m,\qquad H_m=(m-2)![x^{m-2}]\frac{e^{3T(x)}}{(1-T(x))^2},\quad T(x)=xe^{T(x)}
$$
when $m\ge2$; for $m=1$ the deficit is zero. In particular each genuine split loses strictly. Indeed, here $D$ is all $m$ outside vertices, every root choice is forced, and the no-cycle partial maps are exactly the labeled rooted forests on these vertices, oriented toward their roots. The total penalty counts a pair of trees with roots of opposite colors, weighted by the product of their sizes. There are $s(m-s)$ choices for the two designated root labels. For either such root, with $j$ additional vertices, Cayley’s tree count gives $(j+1)^j$ possibilities for its rooted tree with one marked vertex, including $j=0$. Its exponential generating series is therefore $T'=e^T/(1-T)$, because $T=\sum_{n\ge1}n^{n-1}x^n/n!$. The remaining components form a set of ordinary labeled rooted trees, with series $e^T$. The product of these three series gives the formula. All singleton trees already give a positive contribution. [Labeled tree generating functions, Flajolet and Sedgewick, §II.5](https://algo.inria.fr/flajolet/Publications/book.pdf)

