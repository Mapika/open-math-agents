# How long can an adjacent product be missing?

Let `a` be Scott Shannon's A354803 walk, with one-based indexing, and set $b(n)=a(n)a(n+1)$, its companion A354804. The first edge has index 1. Every prime $p$ appears as a term by index $(p-1)^2+2$. If $p_j$ is the $j$th prime and $m\ge1$, **the first $(p_{2m}-1)^2+3$ edges contain every product from 1 through $m$**. By the prime number theorem this deadline is $O(m^2(\log m)^2)$ as $m\to\infty$. The statement concerns the contiguous coverage of the product sequence. For a prime power, coprimality also forces it to appear as one of the two incident terms. [Shannon's walk](https://oeis.org/A354803) · [Companion products](https://oeis.org/A354804) · [Lean proof](Deadline.lean)

**When a prime first appears.** Before any term is divisible by $p$, the candidate $p$ is coprime to the current term and gives an unused product. Greediness bounds the next term by $p$; the first multiple is therefore $p$ itself. All edges before that first multiple have endpoints at most $p-1$. Their distinct positive products leave room for at most $(p-1)^2$ such edges. Consequently $p$ occurs by term $(p-1)^2+2$. At its first appearance, the preceding term is either 1 or the edge label $p$ is still unused. In the latter case 1 is the next term. In either case $p$ is also an edge label by edge $(p-1)^2+2$.

**From primes to a complete interval.** Choose $m$ distinct primes in $(m,P]$. Each is an edge label by edge $(P-1)^2+2$. Suppose $1\le t\le m$ is still missing through the following edge. At any visit to 1 in this range, $t$ is admissible, so the outgoing edge label must be strictly less than $t$. An edge labeled $p>m$ has endpoints 1 and $p$; the 1 must therefore be its right endpoint. The next edge has a positive label less than $t$. Distinct prime edges have distinct successors in the edge sequence, and all successor labels are distinct. This would put $m$ labels into $\{1,\ldots,t-1\}$, which is impossible. For the stated explicit bound, take primes numbered $m+1$ through $2m$.

Ordowski and Sloane described the connection between new primes and visits to 1 in the earlier unrestricted product walk. Ordowski also recorded for the unrestricted walk that each earlier edge label is less than the square of any later label. Since its labels are distinct, that bounds the position of label $t$ there by $t^2$. Sloane tabulated prime vertex and edge positions for that walk. [A348438](https://oeis.org/A348438) · [A348439](https://oeis.org/A348439)

Sigrist gave related observations for an LCM walk. They supply the precedent for the first-prime argument. Counting distinct successor edges gives the finite coverage bound above. The companion permutation and the underlying Lean definitions are in the [preceding proof](products.md). [A088177](https://oeis.org/A088177) · [A088178](https://oeis.org/A088178) · [A317024](https://oeis.org/A317024)

## A sharper bound from the multiplication table

Let $M(x)$ be the number of distinct entries in the ordinary $x$-by-$x$ multiplication table with factors from 1 through $x$. At the first prime occurrence, all earlier edges with both endpoints below $p$ lie in this table for $x=p-1$. Thus the prime term and its edge occur by index $M(p-1)+2$. Applying the same successor count to $m$ primes in $(m,P]$ places all products through $m$ in the first $M(P-1)+3$ edges. This finite bound is the Lean theorem *table_deadline_nth_prime* for $P=p_{2m}$.

Kevin Ford established the order of $M(x)$. Combining his multiplication-table theorem with $p_{2m} \sim 2m\log(2m)$ bounds the first edge index by which all products through $m$ have appeared by

$$O\!\left(\frac{m^2(\log m)^{2-\delta}}{(\log\log m)^{3/2}}\right),\qquad \delta=1-\frac{1+\log\log 2}{\log 2}.$$

This asymptotic upper bound for the coprime walk is a written corollary of Ford's Corollary 3 and the prime number theorem. The Lean proof establishes the finite bound directly. [Ford, *The distribution of integers with a divisor in a given interval*, Corollary 3](https://annals.math.princeton.edu/wp-content/uploads/annals-v168-n2-p01.pdf)
