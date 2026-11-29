# The second-largest count of connected endofunctions

Let every vertex of an $n$-vertex directed graph allow all outgoing arcs except its loop and the arc to $h(i)$, where $h(i)\ne i$. Let $N(h)$ count its weakly connected spanning endofunctions. Write $m=n-1$, let $C_m$ count connected fixed-point-free maps on $m$ labels, and set $S=(m-1)C_m$, Andrew Howroyd's star count. Define, for $m\ge4$,
$$
 T=m^{m-3},\qquad H=m^{m-4}\sum_{j=0}^{m-4}\frac{(m-4)_j}{m^j},
 \qquad G=(m-3)(T+(m-4)H),
$$
where the falling factorial at zero is one.

* For every $n\ge5$, among omission maps with a designated vertex $v$ of omitted indegree $n-3$, the largest $N(h)$ is exactly $S-G$.
* For every $n\ge10^{14}$, the second-largest **distinct** value of $N(h)$ over all omission maps is $S-G$. Up to relabeling, precisely two maps attain this value. In each there is a triangle through $v$, and all off-triangle vertices except one omit $v$. The remaining vertex omits either of the other two triangle vertices.

The [registered Harrary question](https://github.com/lefttosolve2/open-math-agents/pull/59829) concerns the maximum. The argument below uses our [effective large-order comparison](eventual.md) and [one-exception formula](extension.md). [Harrary and Howroyd](https://oeis.org/A359628) · [Pitman's forest counting](https://www.mat.univie.ac.at/~slc/s/s46pitman.pdf).

## Counting after contracting one vertex

On the remaining $m$ labels call the two exceptional tails 0 and 1. Write $a=h(0), b=h(1), y=h(v)$. Then $a\ne0,b\ne1$, and all three are among the remaining labels. For each fixed allowed $v\to w$, contract $v$ into $w$, preserving weak connectivity including the case of a reciprocal edge. Each exceptional row $i$ now has its ordinary loopless choices, minus its omitted target, plus one option pointing to $w$. These options are counted with multiplicity, since the original edge to $v$ and a direct edge to $w$ are distinct.

Let $J(s,t)$ be the number of connected completions of $0\to s,1\to t$ on $m$ labels, with loops forbidden on the other rows. For a single prescribed row, let $D$ be the count for a specified nonloop minus that for a loop. Multilinearity gives
$$
 S-N(h)=([y\ne0]+[y\ne1])D
 -\sum_{w\ne y}\{J(w,w)-J(w,b)-J(a,w)+J(a,b)\}.                 \tag{1}
$$
For example, summing one row's change over $w\ne y$ gives $-D$ if its own label is allowed as $w$, and zero otherwise.

For two prescribed loops $J=0$. For a prescription containing exactly one cycle, $J=cT$, where $c$ is the number of prescribed vertices and their heads already in the basin of that cycle which is one or two here. Indeed each of the $m-2$ remaining choices can be uniform on all $m$ labels. Contract the noncyclic forced trees and the absorbing basin. The probability of reaching the basin from every free component is $c/m$ by the rooted-forest identity in the preceding paper. A connected completion then has no additional loop. For a forest the two edges either form a single three-vertex component or two disjoint pairs. Denote the respective counts by $F_3,F_{22}$.

We compute $F_3-F_{22}=H$. After contraction, the component weights for the iid destination law are their sizes divided by $m$. The fixed-point exclusion subtracts the same probability $1/m$ in both cases: for each component root, its literal loop has probability $1/m$ and all other components reach it with probability its size divided by $m$. As proved in [the birthday-process formula](eventual.md), unrestricted connectivity has probability $\mathbb E(1/L)$, with $L$ the number of distinct draws until the first repeat. This equals $1-\sum_{k\ge2}\Pr(L\ge k)/(k(k-1))$. The probability of $k$ distinct draws is $k!m^{-k}$ times the degree-$k$ elementary symmetric function of the component sizes. Subtract the generating polynomials for the two types in the order $22$ minus $3$. Their difference is $((1+2z)^2-(1+3z)(1+z))(1+z)^{m-4}=z^2(1+z)^{m-4}$. Multiplying the probability difference for connectivity by $m^{m-2}$ gives precisely $H>0$.

A single prescribed nonloop has the same count regardless of its head. For head 1, sum over all loopless choices of the second row to get $2T+(m-2)F_3$. Choosing a head outside the pair instead gives $2F_3+(m-3)F_{22}$. The loop count for one prescribed row is $m^{m-2}=mT$ by Cayley's tree formula. Consequently
$$
 F_3=2T+(m-3)H,\quad F_{22}=2T+(m-4)H,\quad D=(m-2)(T+(m-3)H).
$$

## Comparing every pair of exceptions

The following table gives $S-N(h)-G=A T+B H$. Put $u=m-4, z=\binom u2$. Swapping 0 and 1 and renaming the outside labels exhausts the possibilities. A row with an unavailable outside label is simply omitted. To reproduce the table, insert the preceding four cases of $J$ in (1); the terms with $w\notin\{0,1,a,b,y\}$ are identical and occur $m-|\{0,1,a,b,y\}|$ times.

| $a,b$ | $y$ | $A$ | $B$ |
|---|---|---:|---:|
|1,0|0 or 1|1|4+6u+2z|
|1,0|2|3+u|5+9u+4z|
|1,2|0|1|1+u|
|1,2|1|0|0|
|1,2|2|2+u|2+4u+2z|
|1,2|3|2+u|3+4u+2z|
|2,2|0 or 1|0|0|
|2,2|2|1+u|2+4u+2z|
|2,2|3|1+u|4+4u+2z|
|2,3|0 or 1|0|3+u|
|2,3|2 or 3|1+u|6+5u+2z|
|2,3|4|1+u|7+5u+2z|

All entries are nonnegative and only the two indicated structures give zero. This proves the first assertion.

## Excluding all other omitted indegrees at large orders

Choose $v$ of largest omitted indegree, put $d=n-1-|h^{-1}(v)|$, and let $g$ be the star centered there. The earlier comparison gives
$$
 (S-N(h))/n^n=K X_h+E_h,\quad
 K=\frac{u_n(1-1/n)^{n-1}}{n(n-1)},\quad
 X_h=\frac{(n-1)^2+1-\sum_i|h^{-1}(i)|^2}{2(n-1)}+q_h-1,
 \quad |E_h|\le22000d/n^3,
$$
where $q_h$ counts mutual pairs of omitted arcs, $u_n=C_n/n^n$, and $K\ge1/(16n^{5/2})$ for $n\ge36$. A minimizing-deficit two-exception map $h_*$ above has indegrees $n-3,2,1,0,\ldots$ and no mutual pair, so $X_*=1-4/(n-1)$.

For $3\le d<30$, the other indegrees sum to $d+1$, hence their squares sum to at most $(d+1)^2$. Thus $X_h-X_*\ge d-2-(d(d+1)-4)/(n-1)\ge d/4$ at the stated threshold. For $d\ge30$, the previously proved $X_h\ge d/10$ yields $X_h-X_*\ge d/15$. In either case the difference of main terms is at least $d/(240n^{5/2})$, exceeding $22000(d+2)/n^3$ since $\sqrt n\ge10^7$ and $(d+2)/d\le5/3$. Such maps have strictly larger deficit than $G$.

At $d=0$ the deficit is zero. At $d=1$ it is either zero or $D$ by the one-exception formula. As $D-G=T+2(m-3)H>0$, neither gives a new intermediate value. The equality patterns at $d=2$ are nonisomorphic here: the unique largest-indegree vertex is distinguished and a directed triangle distinguishes its successor from its predecessor. This proves the second assertion.
