# The Keough–Shane bound for disconnected graphs and their complements

Write $d(H)$ for the number of dominating subsets of a finite simple graph $H$. Suppose a graph $G$ with $n$ vertices has a partition into two nonempty parts $A,B$ with no crossing edge. The parts may contain any number of connected components. Write $a=|A|$, $b=|B|$, $s=\lfloor n/2\rfloor$, $t=\lceil n/2\rceil$ and $M_j=2^j-1$.

**Claim.** $d(G)+d(\overline G)\le2M_sM_t+2$.

For each part set $f_A=M_a-d(G[A])$ and $g_A=d(\overline{G[A]})-1$, with analogous notation for $B$. Both parameters are nonnegative. If $f_A=0$, every singleton dominates $G[A]$, so $G[A]$ is complete and $g_A=0$. If $f_A>0$, the two endpoints of any missing edge give two distinct singletons that fail to dominate, so $f_A\ge2$. Always $g_A\le M_a-1$.

A subset dominates $G$ precisely when its intersections dominate their respective parts. In $\overline G$ every subset meeting both parts dominates. Each nonempty subset supported in just one part dominates $\overline G$ precisely when it dominates the complementary induced graph on that part. These observations give the exact identity
$$
d(G)+d(\overline G)=2M_aM_b+2+g_A+g_B-\bigl(M_b f_A+M_a f_B-f_A f_B\bigr).
$$

For fixed $a+b$, the quantity $2^a+2^b$ is minimized at the balanced exponents, by repeatedly transferring one unit from the larger exponent to the smaller. Hence $M_aM_b\le M_sM_t$.

If both $f_A,f_B$ vanish, the identity proves the claim. If both are positive, the subtracted expression is nondecreasing in each parameter throughout $0\le f_A\le M_a$, $0\le f_B\le M_b$. At $(1,1)$ its value is $M_a+M_b-1>g_A+g_B$. This proves the claim in the second case.

In the remaining case, exchange parts so that $f_A>0=f_B$. The deficit is at least $2M_b$ and the only surplus is $g_A\le2^a-2$. To finish it suffices to show
$$
 2(M_sM_t-M_aM_b)+2M_b\ge 2^a-2.
$$
Subtracting the right side leaves $2^a+2^{b+2}-2(2^s+2^t)\ge0$ by exponent balancing at total exponent $n+2$. This proves the claim. By symmetry it also proves the bound whenever the complement is disconnected. In particular it applies to every cograph on at least two vertices.

Keough and Shane state the unrestricted [conjecture](https://arxiv.org/abs/1808.05576) and give the complete multipartite case. Sanh proves the bound for [all bipartite graphs](https://arxiv.org/abs/2607.25188). The formula counting dominating sets of a disjoint union and of a complete graph join is elementary and standard.
