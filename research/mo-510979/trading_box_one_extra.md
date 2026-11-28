# One extra trade from two optimal odd orders

**Theorem.** Let $k\ge5$ be odd and suppose the incidence lower bound is attained at both orders $k$ and $k+2$. For every $n\equiv 2k(k+2)+1\pmod{4k(k+2)}$, the minimum number of trades is either $\binom n2$ or $\binom n2+1$. This yields a uniform one-trade gap for infinitely many primes three modulo four. The earlier general odd upper bound exceeds the lower bound by $(n-1)/2$. [Source question](https://mathoverflow.net/questions/510979) · [Earlier upper bound](https://math.stackexchange.com/questions/5134286) · [Generator and direct replay](trading_box_one_extra.py)

For $k=5$ this gives all orders 71 modulo 140; for $k=7$ it gives all orders 127 modulo 252. Existing optimal schedules supply each odd $k$ from 5 through 23. [Small-order and sparse-support certificates](trading_box_sparse.cert) · [Other finite certificates](trading_box_schedules.cert) · [Orders one modulo four](trading_box_quarter_family.md)

Write $m=n-1=2h$ with $h$ an odd multiple of $k(k+2)$. We work on $m$ ordinary indices modulo $m$ and one extra index $H$. Relabeling tokens allows us to prescribe any initial matching. A trade can equivalently be specified by its pair of tokens: inverting every configuration interchanges the token and box coordinates.

## Preparing the three central displacements

We first construct a prefix ending at the identity. Define $Q(j)=j+1$ and obtain $P$ from $j\mapsto j-1$ by interchanging its outputs at 0 and 1. Both $Q$ and $Q^{-1}P$ are $m$-cycles. Indeed $Q^{-1}(j-1)=j-2$ has precisely two cycles, the two parities, and interchanging its outputs at two indices in distinct cycles joins them.

Begin temporarily with physical box $H$ holding ordinary token $P(0)$, box 0 holding token $H$, and the other boxes $j$ holding $P(j)$. Identify the extra physical box with ordinary row 0 solely for the following star. Starting after 0, follow the cycle $Q^{-1}P$ and swap box $H$ with each of its other $m-1$ rows. After these trades the ordinary labels in those rows, with $H$ representing row 0, are $Q(j)$. To see this, if $y$ follows $x$ on the cycle, then $Q(y)=P(x)$.

Now walk token $H$ from box 0 through the $m-1$ other ordinary boxes following the cycle $Q^{-1}$, then into the extra box. The displaced token at each next index is the preceding index, and the last ordinary box receives $Q(0)$. The resulting configuration is the identity. The extra token and extra box have completed all their incidences.

Transpose this entire prefix. Each ordinary token $j\ne0$ has now visited $P(j),Q(j),j$, and token 0 has visited only ordinary box 0. Each also visited the extra box. All these visits were distinct. In particular the ordinary sets are $\{-1,1,2\}$ for token 1 and $\{j-1,j,j+1\}$ for $j\notin\{0,1\}$.

Exchange boxes 0 and 1. Call the token currently at $j$ the *token starting at* $j$ in the remainder of the construction. Those starting at 0 and 1 now have visited, respectively, ordinary sets $\{-1,0,1,2\}$ and $\{0,1\}$. All other ordinary sets remain the three consecutive indices displayed above.

## Covering the remaining displacements in groups

For a residue $a$, put $F_a(j)=j+(-1)^j a$. For each fixed $j$ these are all $m$ positions as $a$ varies. Each $F_a$ is a permutation. We will cover exactly the positions $F_a(j)$ for $a\notin\{-1,0,1\}$ for every token starting at $j$. Such a visit to $F_a(j)$ is counted here only upon arrival. If $a,b$ have opposite parities, $T=F_bF_a^{-1}$ exchanges the physical parity classes and has order two: on each parity class it is translation by one constant, with opposite constants on the two classes. A round of $m/2$ disjoint trades can therefore pass from row $F_a$ to row $F_b$.

Partition the allowed residues into the following groups. Among the even residues, take the single coset $2+\langle m/(k+2)\rangle$ of size $k+2$ and leave the other allowed even residues as singletons. Among the odd residues, take $3+\langle m/k\rangle$ of size $k$ and leave the other allowed odd residues as singletons. The steps are at least $2k$ and $2(k+2)$, respectively, so neither coset contains an excluded residue. There are $h-k-2$ even groups and $h-k-1$ odd groups. Alternate the group parities, beginning and ending with odd. Within each parity put its nonsingleton first, so that both large groups have a subsequent group. Designate $a=2$ and $a=3$ as their respective first residues, and use the unique entry of a singleton otherwise. The initial row is $F_0$.

Enter a group at its designated row $F_a$. For a nonsingleton of size $d$, all $d$ required positions of a given token form the physical coset of $\langle m/d\rangle$ containing its current box. Let $F_b$ be the next designated row. The involution $T=F_bF_a^{-1}$ permutes the physical cosets in pairs, one even and one odd, because the subgroup has even step and $T$ is a translation on each parity class.

In one coset of each pair run a covering schedule for $d$ boxes of length $\binom d2$. In the other run its reversed word under $T$. Reversing the trades still covers all incidences after a relabeling, and the physical endpoint permutations are inverses under $T$. Thus their combined endpoint permutation $D$ satisfies $TDT=D^{-1}$. The transition from these actual endpoints to $F_b$ is $TD^{-1}$, which is an involution and swaps physical parities, hence has no fixed point. Perform its $m/2$ disjoint trades. This provides the required entry into the next group. For a singleton the same argument uses $D=1$. The required internal schedules exist by hypothesis. The generator reads verified local schedules from the linked certificates or constructs them using the one-modulo-four theorem.

Between the end of the preparation and the end of this construction, each ordinary token has now made exactly $m-3$ moves, one arrival for each allowed $a$. All are distinct within this part. For every token starting outside $\{0,1\}$ these visits complete its coverage. The token starting at 0 revisits box 2 once and is complete. The token starting at 1 still lacks exactly box 2. Exchange its current box with box 2 to finish.

The total number of trades is
$$
(2m-1)+1+\frac{m(m-3)}2+1=\binom{m+1}{2}+1.
$$
The incidence lower bound supplies the other side. Dirichlet’s theorem applies since $2k(k+2)+1$ is coprime to $4k(k+2)$.

## Independent internal review

One reviewer reconstructed the transposed prefix backwards, varied the group order and the parity used to label cosets, and independently verified the exact sets of prior visits and the single missing incidence immediately before the last trade. Their replay covered 961,042 trades across twelve orders and seven twin pairs. A second reviewer independently checked 1,668,248 trades in eight members of the first progression with randomized coset labels, a different order-seven schedule and independently arranged singleton groups. The main objection was that the local schedule may end in an arbitrary permutation of its coset. Pairing the two internal schedules by inverse conjugation proves that the actual connector is still a fixed-point-free involution. During review the odd coset's printed step was corrected to $m/k$ in the general statement.

After that correction, the second reviewer also checked the general strides, group counts and Dirichlet coprimality and replayed all ten first representatives for $k=5,7,\ldots,23$. These 1,934,456 trades gave full coverage with exactly two repeated arrivals per schedule.
