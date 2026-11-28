# A middle-third bound for sum-intersecting families

Let a family of subsets of `[n]` have the property that every pair of its members has an intersection containing $x,y,z$ with $x+y=z$. The two summands may coincide. We obtain the density bound $4/13$ from the Fourier inequality of Berger and Mani. Their published bound is $8/25$, and their conjectured sharp bound is $1/4$. They explicitly anticipate improvements by a more detailed analysis of the dilation probabilities. [Berger and Mani, Lemma 2.2 and Theorem 1.3](https://arxiv.org/html/2304.14167)

For a finite set $S$ of positive integers and a uniform point $t$ of the circle, write $X(t)$ for the number of $a\in S$ with fractional part of $at$ in $[1/3,2/3)$. Set $p_j=\Pr(X=j)$, $k=|S|$. Endpoints can be discarded throughout. Dividing all frequencies by a common factor preserves the distribution, since integer dilation preserves uniform measure. For nonempty $S$ take its gcd to be one. Berger and Mani's lemma gives density at most $1/(1+c)$ if every $S$ satisfies
$$
(-1)^k(cp_0-bp_1)\ge-1.
$$
Use $c=9/4, b=3/2$.

## Odd sizes

For $k=1$, $p_0=2/3, p_1=1/3$ give equality. For $k\ge3$ it suffices that $p_0\le4/9$, and deleting all but three elements can only increase $p_0$.

For distinct $a,b$, Shakan's pair formula gives the simultaneous hit probability $1/9+(2/9)E(a,b)$. For reduced ratio $a/b=u/v$, $E(a,b)=\chi_3(uv)/(uv)$, where $\chi_3$ is the nonprincipal character modulo three. Inclusion-exclusion for three frequencies bounds their zero-hit probability by $1/3+(2/9)\sum E(a,b)$, summing over their three pairs. Positive errors have reduced products $4,7,10,\ldots$. In the absence of a ratio $4$ or $1/4$ the sum is at most $3/7$. In the presence of exactly one such pair, the other two pairs cannot both have reduced product seven, since the quotient of two ratios in $\{7,1/7\}$ belongs to $\{1,49,1/49\}$. Hence the sum is at most $1/4+1/7+1/10<1/2$. When there are two such pairs the triple is a dilation of $\{1,4,16\}$. Its zero-hit probability is $18/48=3/8$, by testing the 48 intervals of length $1/48$ with all breakpoints at interval ends. This proves $p_0\le4/9$. Berger and Mani already identified the sharper value $7/18$ in their Remark 2.10. [Shakan, Proposition 1](https://arxiv.org/abs/2207.14210)

## Even sizes and tripling

At $k=0$ the multiplier is $9/4$. At $k=2$, $p_1\le\mathbb E X=2/3$. For $k\ge4$, condition on the image $y=3t\bmod 1$. Its three equiprobable lifts are $t_j=(y+j)/3$, $j=0,1,2$. Write $m$ for the number of frequencies coprime to three and $d=k-m$. By normalization $m>0$. Each of the $m$ frequencies hits exactly one lift, because its three values are equally spaced. Every multiple of three has the same indicator at all three lifts. Write $H$ for the sum of those common indicators, so $\mathbb E H=d/3$. The three hit counts sum to $3H+m$. Shakan uses the three translates of a circle point by multiples of one third to organize the hit count. Here the lifted counts control the probability of exactly one hit. [Shakan, pp. 2–3](https://arxiv.org/pdf/2207.14210)

If $m\ne3$ the three counts cannot all be one. Thus $p_1\le2/3$. If $m=3, d\ge3$, the conditional probability of one hit is at most one for $H=0$, at most $2/3$ for $H=1$, and zero for $H\ge2$. Each bound is at most $1-H/d$. Averaging again yields $p_1\le2/3$. This proves the Fourier inequality in all even cases except $k=4,m=3,d=1$.

## The four-frequency exception

The three frequencies coprime to three assign themselves to labeled lifts. Their occupancy counts have type $111$, $210$, or $300$, up to permutation. Let $C$ be the number of unordered pairs of these three frequencies assigned to the same lift, so its three possible values are $0,1,3$.

Conditional on $H=0$, the one-hit probability is at most one minus $3/2$ times the conditional zero-hit probability, as seen from these three types. Conditional on $H=1$, it is at most $1/3$ plus the conditional probability of four hits. Since $H=1$ has measure $1/3$ and zero hits occur only when $H=0$, we obtain
$$
p_1\le 7/9-3p_0/2+p_4.
$$
The image of the four-hit event under doubling belongs to the zero-hit event. Furthermore, a pair of preimages separated by $1/2$ cannot both have four hits, since some frequency is odd. Thus $2p_4\le p_0$, giving $p_1\le7/9-p_0$. To conclude $bp_1-cp_0\le1$, it suffices to show $p_0\ge2/45$.

For a fixed pair of frequencies among the three, the probability over $y$ that they are assigned to the same lift is three times their unconditioned simultaneous hit probability. Consequently
$$
\mathbb E C=1+(2/3)\sum E(a,b)
$$
with the sum over the three pairs of frequencies coprime to three. At most two of the errors are negative, since the signs are products of their characters modulo three.

If this triple contains no pair of ratio $2$ or $1/2$, every negative error is at least $-1/5$. Hence $\mathbb E C\ge11/15$. On $H=0$ the contribution to $\mathbb E C$ is at most $(9/2)p_0$, since the types with collisions have conditional zero-hit probabilities $1/3$ and $2/3$, respectively. On $H=1$, the collision count is at most one plus twice the indicator of type $300$. The event $H=1$ with type $300$ has measure $3p_4$. Thus
$$
11/15\le\mathbb E C\le 1/3+(9/2)p_0+6p_4\le1/3+(15/2)p_0.
$$
This gives $p_0\ge4/75$.

If the triple contains a doubling pair, type $300$ has probability zero. For any such triple the sum of the three errors is at least $-3/4$. Indeed, two negative errors of size $1/2$ force a triple proportional to $\{1,2,4\}$ and the third error is $1/4$. Otherwise the negative errors together contribute at worst $-1/2-1/5$. Therefore $\mathbb E C\ge1/2$. Type $210$ contributes exactly one collision and, on $H=0$, a conditional zero-hit probability of $1/3$. This gives $1/2\le\mathbb E C\le1/3+3p_0$, hence $p_0\ge1/18$.

Both bounds imply $p_0\ge2/45$. The Fourier inequality follows for every finite set of frequencies and yields the claimed $4/13$ bound. This argument leaves the conjectured density $1/4$ unresolved.
