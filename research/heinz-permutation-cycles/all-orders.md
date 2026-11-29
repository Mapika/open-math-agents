# The ordinary limit and periodic corrections for A246073

Take a uniform permutation of $2n$ labels, and prescribe a set of $h$ labels on which its $n$th power must be the identity. Write $P(n,h)$ for the probability of that event, so Heinz's $a(n)=(2n)!P(n,n)$. The ordinary limit of the ratio in Kotěšovec's conjecture exists and equals $2/\sqrt\pi$. In fact, for each fixed $\alpha>0$ and each positive integer $J$, uniformly for $2\alpha n\le h\le 2n$,
$$
P(n,h)=\sum_{r=1}^{J}\frac{c_r(n)}{n^r}+O_{J,\alpha}(n^{-J-1}).
$$
The coefficients are bounded periodic functions independent of $h$. In particular $P(n,h)-P(n,2n)=O_{A,\alpha}(n^{-A})$ for every fixed $A>0$. [A246073](https://oeis.org/A246073) · [A246072](https://oeis.org/A246072)

For $c_r(n)$, list every nondecreasing solution of
$$q_1^{-1}+\cdots+q_r^{-1}=2,\qquad q_i\in\mathbb N_{>0}.$$
Retain the solutions for which each $q_i$ divides $n$. A retained solution with multiplicities $m_q$ contributes $\prod_q q^{m_q}/m_q!$. This is the standard cycle-type probability for the lengths $n/q_i$, after extracting $n^{-r}$. Explicitly, with $[d\mid n]$ denoting an indicator,
$$
c_1=0,\quad c_2=\tfrac12,\quad c_3=2[2\mid n],\qquad
c_4=\tfrac23[2\mid n]+\tfrac92[3\mid n]+16[4\mid n]+36[6\mid n].
$$
The four denominator patterns at order four are $(2,2,2,2),(1,3,3,3),(1,2,4,4),(1,2,3,6)$. At order three the only pattern is $(1,2,2)$. Thus $P(n,n)=1/(2n^2)+2[2\mid n]/n^3+O(n^{-4})$. The central binomial coefficient asymptotic applied to $(2n)!/(2n^2)$ gives the ordinary limit in the source normalization.

### A gap for short unit-fraction sums

For each fixed $J$ there is $\delta_J>0$ such that every sum of at most $J$ positive unit fractions strictly less than $2$ is at most $2-\delta_J$. Also there are only finitely many multisets of at most $J$ denominators with sum of reciprocals exactly $2$. To see both statements, sort the denominators, padding with infinity to length $J$. From any sequence of lists one can pass to a subsequence along which each coordinate is constant or tends to infinity. If the sums approach $2$, the eventually constant finite coordinates alone sum to $2$. Each further finite term is positive. This excludes approach strictly from below and forces a sequence of exact solutions on this subsequence to be eventually identical. In particular all the displayed $c_r$ are periodic.

### Removing the prohibited cycles

Call a cycle good if its length divides $n$. For fixed $n$, let $G(k)$ and $H(k)$ be the probabilities, on $k$ labels, that all cycles are good or all are bad, respectively, with $G(0)=H(0)=1$. The probability that the bad cycles occupy exactly $b$ of the $2n$ labels is $G(2n-b)H(b)$: choose their support, and independently count permutations on it and its complement. Conditional on this event of positive probability the support is uniform among the $b$-subsets. Its probability $w_b$ of avoiding the marked set is $\binom{2n-h}{b}/\binom{2n}{b}\le (1-\alpha)^b$ for $b>0$, with $w_0=1$. In particular for $b\ge \delta_J n/2$ the total contribution is exponentially small, since the probabilities $G(2n-b)H(b)$ sum to one. The case $h=2n$ simply has $w_b=0$ for $b>0$.

For the other values of $b$, start at $k=2n-b$ and repeatedly expose the cycle of the least remaining label. Its length is uniform from $1$ to $k$, and the remaining permutation is uniform, giving
$$
G(k)=\frac1k\sum_{d\mid n,\ d\le k}G(k-d)\qquad(k>0).
$$
After $s\le J$ such removals, a positive remaining size equals
$$ n\left(2-\sum_{i=1}^s\frac1{q_i}\right)-b,\qquad q_i=n/d_i.$$
It is at least $\delta_J n-b>\delta_J n/2$. If $0<b<\delta_J n/2$, the remaining size cannot be zero in $J$ or fewer removals: that would give a unit-fraction sum strictly between $2-\delta_J$ and $2$. If $b=0$, all paths terminating in $J$ or fewer removals consist exactly of the complete good cycle types defining the $c_r$. In these complete types there are no other cycles.

At each unfinished node there are at most $\tau(n)$ possible good lengths, each with conditional probability at most $2/(\delta_J n)$. The portion left after excluding all completions of at most $J$ cycles therefore has weight at most $(2\tau(n)/(\delta_J n))^{J+1}$: apply $J+1$ exposures, bounding the still-unseen completion probability by one. This argument includes paths completing at the last exposure. Summing over the small $b$ costs at most $\sum_b w_b\le1/\alpha$, since $H(b)\le1$; the bound also holds for $\alpha=1$. The elementary divisor estimate $\tau(n)=n^{o(1)}$ now gives a remainder $O_{J,\alpha}(n^{-J-1+o(1)})$. Applying this estimate with $J+1$ and using boundedness of $c_{J+1}$ gives the stated $O_{J,\alpha}(n^{-J-1})$ remainder.

Heinz supplied exact computations, and Kotěšovec conjectured a decimal liminf. The cycle-type formula and exploration by revealing the first cycle are classical. Warlimont and Niemeyer–Praeger treated related order-divisibility probabilities. The latter authors' Theorem 1.1 and Remark 1.3 already identify the contribution of pairs of long divisor cycles at degree $N$ and exponent $rN$, with integral $r\ge1$. Adrian Beker's Proposition 4.1 estimates exact-order probabilities near the degree and identifies a periodic correction from a split cycle. Here the exponent is half the degree, and a prescribed positive fraction of fixed labels in the power suffices to retain the complete expansion for the global order-divisibility condition. [Niemeyer–Praeger](https://arxiv.org/abs/1702.07406) · [Beker](https://arxiv.org/abs/2510.11698)

### How many marked labels suffice?

In fact for any sequence $0\le h(n)\le2n$, the following are equivalent:
$$
P(n,h(n))-P(n,2n)=O_A(n^{-A})\ \text{for every }A>0
\qquad\Longleftrightarrow\qquad
\frac{h(n)}{\log n}\longrightarrow\infty.
$$
For sufficiency discard $b=0$, which is exactly the global contribution. For $b\ge\delta_J n/2$, avoiding $h$ marked labels has probability at most $\exp(-\delta_J h/4)$, smaller than every fixed inverse power. For $0<b<\delta_J n/2$ use the same $J+1$ exposures as above. There are at most $2n$ choices of $b$, giving $O_J(n^{-J+o(1)})$ even using the trivial bound $w_b\le1$. Take $J>A$.

Conversely, if the quotient fails to tend to infinity, choose a constant $C$ and an infinite subsequence with $h\le C\log n$. Count a good $n$-cycle containing every marked label, with the complement permutation having at least one bad cycle. There is exactly one $n$-cycle in each permutation so obtained, and the resulting event is disjoint from the global condition. Its probability is
$$
\frac1n\frac{\binom{2n-h}{n-h}}{\binom{2n}{n}}(1-G(n))
=\frac{1-G(n)}{n}\prod_{j=0}^{h-1}\frac{n-j}{2n-j}.
$$
The complementary probability $G(n)\le\tau(n)/n=o(1)$ follows by exposing one cycle. Eventually $h\le n/2$ on the subsequence and each factor is at least $1/4$, so the difference is at least $\tfrac12 n^{-1-C\log 4}$. The argument also covers $h=0$, with an empty product. Thus no fixed multiple of $\log n$ guarantees agreement to every algebraic order.
