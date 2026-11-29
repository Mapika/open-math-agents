# Eventual exactness of Harrary’s diagonal and its two extremizers

For a fixed-point-free function $h:[n]\to[n]$, let $N(h)$ count the weakly connected maps $f$ satisfying $f(i)\notin\{i,h(i)\}$ at every vertex. The maximum over $h$ is Yali Harrary’s $T(n,n-2)$. Write $C_m$ for the number of connected fixed-point-free maps on $m$ labeled vertices. Andrew Howroyd's attaining construction has $h(i)=v$ for $i\ne v$ and $h(v)=w\ne v$. We call this omission map a star. [Harrary and Howroyd](https://oeis.org/A359628) · [Connected fixed-point-free maps](https://oeis.org/A000435)

**Theorem.** For every $n\ge10^{14}$,
$$T(n,n-2)=(n-2)C_{n-1}.$$
Up to relabeling, exactly two omission maps attain the maximum. They are a star, and a directed triangle with every other vertex pointing to the same vertex of the triangle. The threshold is a sufficient bound from explicit error estimates. The separate finite enumeration reaches $n=14$.

Here is a quantitative comparison that also applies to omission maps far from the maximum. Put $u_n=C_n/n^n$, denote omitted indegrees by $d_i$, and put
$$
\rho_h=\frac{\sum_i d_i(d_i-1)}{n(n-1)},\qquad q_h=\#\{\text{unordered directed two-cycles of }h\}.
$$
Choose $v$ of largest indegree. Compare $h$ with the star $g$ having center $v$ and $g(v)=h(v)$. They differ on exactly $d=n-1-d_v$ rows. Uniformly in $h$,
$$
\frac{N(g)-N(h)}{n^n}=
\frac{u_n(1-1/n)^{n-1}}{n-1}
\left(\frac{\rho_g-\rho_h}{2}+\frac{q_h-1}{n}\right)
+O\!\left(\frac d{n^3}\right). \tag{1}
$$
The error proportional to $d$ is important when only two rows differ.

### A connected probability after forcing arrows

Choose the images of an unrestricted random map independently uniformly in $[n]$. Write $P_n$ for its connectivity probability, and $S_t=(n)_t/n^t$ for the probability that $t$ iid uniform labels are distinct. More generally, when images are independently drawn from the common probability vector $p$ on finitely many vertices, the connectivity probability is $\mathbb E(1/L)$, where $L$ is the number of distinct iid draws preceding the first repetition. Indeed, for a prescribed nonempty cyclic set $A$ of size $\ell$, the cycles using exactly these vertices have total probability $(\ell-1)!\prod_{i\in A}p_i$. The probability that every remaining vertex reaches $A$ is $p(A)$. To see this last formula, exclude every cycle outside $A$ by inclusion–exclusion: on each nonempty set of $s$ chosen vertices, the sum over its permutations weighted by $(-1)^{\#\mathrm{cycles}}$ is $-1$ for $s=1$ and zero for $s\ge2$ by permutation sign cancellation. This yields $1-\sum_{i\notin A}p_i=p(A)$. In the birthday process, the probability that precisely these $\ell$ labels are visited before repeating is $\ell!\prod_{i\in A}p_i\,p(A)$. These classical rank-one mapping and birthday constructions are used here only for counting. [Pitman](https://www.mat.univie.ac.at/~slc/s/s46pitman.pdf) · [Aldous, Miermont and Pitman](https://www.stat.berkeley.edu/~aldous/Papers/me108.pdf)

In particular $nP_n=\sum_{t=1}^n S_t$. A connected map with a fixed point is a rooted tree with a loop on its root, so $u_n=P_n-1/n$. Also $P_n\asymp n^{-1/2}$, since $S_t\le\exp(-t(t-1)/(2n))$ and $S_t$ is bounded below by a positive constant for $t\le\sqrt n$ and large $n$, by the product formula. In fact $\sqrt n P_n\to\sqrt{\pi/2}$ by rescaling the same sum; bounded $t/\sqrt n$ gives $S_t=\exp(-t(t-1)/(2n)+O(t^3/n^2))$.

Prescribe $k$ arrows of $h$, with their tails the set $S$. If these arrows form a forest, their components, singletons included, each have one free root. Contracting gives a map with independent target probabilities $p_i=s_i/n$, where $s_i$ are the component sizes. Conditional probability of connectivity with an *original* fixed point is $1/n$: for each possible free root, its probability of pointing to itself is $1/n$, and the probability all other components reach its component is $s_i/n$. Summing gives $1/n$, even if contraction leaves just one component.

Let $M=\sum_i s_i(s_i-1)$. The difference between contracted and ordinary connectivity probabilities is
$$
B_n M+R,\qquad B_n=\frac{\sum_{t=2}^n S_t}{2n(n-1)}=\frac{u_n}{2(n-1)},\qquad |R|\le C(k+1)^4/n^2. \tag{2}
$$
Indeed summation by parts in $\mathbb E(1/L)$ gives the sum, for $2\le t\le n$, of $S_t/[t(t-1)]$ times the probability that a uniform $t$-subset contains some pair of distinct original vertices in the same component. There are $M/2$ such pairs, each hit with probability $(t)_2/(n)_2$, giving the displayed main term. Bonferroni bounds its error by the sum over pairs of distinct pairs. Since merging $k$ edges gives $M\le k(k+1)$, there are $O((k+1)^4)$ terms. The sets of three or four labels involved are hit with probability at most $(t)_3/(n)_3$. In fact $\sum_{t=1}^n t S_t=n$, since $(t/n)S_t=S_t-S_{t+1}$ with $S_{n+1}=0$. This proves (2) with an absolute constant for $n\ge6$, also after subtracting original fixed points.

If the prescribed arrows contain two or more cycles, connectivity is impossible. If there is exactly one, every free-root component must reach the basin already attached to it. Contract and declare this basin absorbing; the same cycle exclusion gives probability $b/n$ where $b\le k$ is its number of vertices. There can be no original fixed point in a connected completion, since $h$ is fixed-point-free.

### Compare inclusion–exclusions before bounding the error

For either omission map $e\in\{g,h\}$ let $F_e(S)$ be the conditional probability of a connected fixed-point-free completion on prescribing $f(i)=e(i)$ for $i\in S$. Let $I_e(S)$ indicate a prescribed cycle, and set
$$
H_e(S)=2k+\sum_{\substack{i,j\in S\\i\ne j}}[e(i)=e(j)].
$$
When no prescribed head belongs to $S$, all nontrivial components are stars, and $H_e=M$. If $S$ is a uniform $k$-subset, then $\mathbb E H_e=2k+k(k-1)\rho_e$. In everything below the constants are absolute, and the bounds hold simultaneously for $0\le k\le n$, $n\ge6$. Write $J=k+1$.

Let $E$ mean that $S$ meets the $d$ edited rows. On its complement $F_g=F_h$ and every error in comparing the two prescriptions cancels exactly. On $E$, formula (2) contributes error $O(J^4/n^2)$ per forest, hence $O(dJ^5/n^3)$ on averaging, since $\Pr(E)\le kd/n$. Replacing $M$ on forests and zero on cyclic prescriptions by $H_e$ introduces an additional error only if a prescribed head belongs to $S$. On $E$ this requires either $v$ together with an edited tail, or an edited tail $i$ together with $h(i)$. Indeed every unedited tail except $v$ points to $v$ in both maps. There are at most $2d$ specified two-element sets. Their probability is at most $2d(k)_2/(n)_2$. Both $H_e$ and $M$ are $O(J^2)$, so the additional expected error including the factor $B_n=O(n^{-3/2})$ is $O(dJ^4/n^{7/2})$.

Assume $d\ge1$ (otherwise (1) is exact). Each cycle of $h$ other than a possible inherited star two-cycle includes an edited edge. Thus $q_h\le d+1$ and the total number of cycles of length at least three is at most $d$. For each longer cycle to be prescribed at least three fixed labels on it must belong to $S$. The difference between the indicator of any prescribed cycle and the count of prescribed two-cycles is bounded in expectation by
$$
d\frac{(k)_3}{(n)_3}+\binom{d+1}{2}\frac{(k)_4}{(n)_4}
=O(dJ^4/n^3),
$$
using $d\le n$, disjointness of two-cycles and the union bound. For $g$ there is precisely one cycle and it has length two. Hence
$$
\mathbb E(I_g-I_h)= (1-q_h)\frac{(k)_2}{(n)_2}+O(dJ^4/n^3).
$$
The $b/n$ contributions on cyclic prescriptions summed for both maps are at most $O(dJ^3/n^3)$: at most $d+2$ cycles in the two maps altogether (or $2d+2$ under the looser separate bounds), each requires two fixed labels, and $b\le k$.

Combining the forest and cyclic cases, the common baseline $u_n$ is removed precisely when a prescription is cyclic. Therefore
$$
\mathbb E(F_g-F_h)=
 B_n k(k-1)(\rho_g-\rho_h)
 +u_n(q_h-1)\frac{(k)_2}{(n)_2}
 +O(dJ^5/n^3).
$$
Inclusion–exclusion now multiplies the $k$th expectation by $(-1)^k\binom nk/n^k$. The absolute errors sum to $O(d/n^3)$ because $\sum (k+1)^5/k!$ is finite. The sum of these signed weights times $k(k-1)$ is $(1-1/n)^{n-1}$ by differentiating the binomial theorem twice. Substitution gives (1).

### Select the extremizers

Suppose $d\ge2$. We claim the parentheses in (1) are at least $d/(10n)$ for $n$ sufficiently large, uniformly in $d$. The sum of squared star indegrees equals $(n-1)^2+1$. Every $h$ has $\sum d_i^2\le n(n-1-d)$, so the parentheses are at least $(d-1)/(2(n-1))-1/n$, which is at least $d/(10n)$ for $d\ge4$. For $d=2,3$ use instead $\sum d_i^2\le(n-1-d)^2+(d+1)^2$, since the other indegrees sum to $d+1$. The resulting bound is $d(n-2-d)/(n(n-1))-1/n$, sufficient in both cases. Since $u_n\asymp n^{-1/2}$, the positive term in (1) is $\gg d/n^{5/2}$ and exceeds the absolute error for all sufficiently large $n$. Thus every maximizer has $d=0$ or $1$.

For $d=0$ Howroyd's star gives $(n-2)C_{n-1}$. For $d=1$ write $u$ for the exceptional row, $x=h(u)$ and $y=h(v)$. Put $m=n-1$. In the other $m$ vertices let $J_z$ count connected maps with $u\to z$ prescribed and all other rows fixed-point-free. Changing $u$'s omitted target from $v$ to $x$ loses $(m-1)J_x$ choices and gains $\sum_{z\ne y}J_z$ by contracting $v\to z$. All $J_z$ with $z\ne u$ equal $C_m/(m-1)$, while $J_u=m^{m-2}$. For $m\ge3$, $J_x>J_u$: replacing the root loop by $u\to x$ injects the rooted trees, and maps with $u\to x$ and $x$ on a two-cycle avoiding $u$ give additional examples. Consequently the change is zero exactly when $y=u$. This yields exactly the claimed directed triangle with common center for all remaining omitted arcs.

### An explicit sufficient threshold

For $n\ge6$ use $(k)_a/(n)_a\le 2^{a-1}J^a/n^a$ for $a=2,3,4$ (all factors after the first in $(n)_a$ are at least $n/2$). The error in (2) has absolute value at most $J^4 n/[8(n)_3]\le J^4/n^2$ by $\sum tS_t=n$ and at most $M^2/8$ distinct pairs of pairs. Thus its contribution to the differential expectation is at most $2dJ^5/n^3$. For the replacement by $H_e$ use the sum of the two individual absolute differences at most $4J^2$, the at most $2d$ specified pairs, and $B_n\le1/n$. This costs at most $16dJ^4/n^3$. Longer cycles and double two-cycles cost at most $12dJ^4/n^3$ before multiplication by $u_n\le1$, since $\binom{d+1}{2}\le d^2\le dn$. The cyclic basin probabilities cost at most $6dJ^3/n^3$ using the sharper count $d+2\le3d$. In all, the unconditional error in (1) has absolute value at most
$$
\frac{36d}{n^3}\sum_{k\ge0}\frac{(k+1)^5}{k!}
=\frac{36\cdot203 e\, d}{n^3}<\frac{22000d}{n^3}.
$$
The sum follows by expanding $(k+1)^5$ in falling factorials, or applying $(x\,d/dx+1)^5$ to $e^x$ at $x=1$.

For $n\ge36$ the earlier elementary inequalities give parentheses at least $d/(10n)$ for every $d\ge2$. The bound $S_t\ge1-\binom t2/n\ge1/2$ for $t\le\sqrt n$ implies $nu_n\ge\lfloor\sqrt n\rfloor/2-1\ge\sqrt n/4$. Furthermore $(1-1/n)^{n-1}\ge e^{-1}>1/4$ by $(1+1/(n-1))^{n-1}\le e$. The main term in (1) is at least $d/(160n^{5/2})$. For $\sqrt n\ge10^7$ this strictly exceeds $22000d/n^3$. This gives the stated cutoff without an unspecified constant.
