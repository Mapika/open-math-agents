# A scalar recurrence for Sigrist's factorial-base sequence

**Status.** Partial result on Rémy Sigrist's [A279732](https://oeis.org/A279732). Sigrist observed that the sequence contains every factorial and that a partial sum of the form $k!-1$ forces every subsequent term to be a multiple of $k!$. His [PARI program](https://oeis.org/A279732/a279732.gp.txt) computes each successive term from all digits. We obtain an unconditional divisibility law for every factorial, an exact scalar test for each possible hit, and a two-term asymptotic for factorial positions. Infinitude of exact hits remains open.

Put $T_b=b(b+1)/2$ and $b(x)=\max\{b:T_b\le x\}$. Starting at $x_1=r$, while $x_j>0$ put $l_j=b(x_j)$ and $x_{j+1}=x_j-T_{l_j}$. Let $d$ be the number of steps. Write
$$
E(r)=\sum_{j=1}^d j l_j,\qquad L(r)=\sum_{j=1}^d l_j .
$$
The sums and $d$ are zero for $r=0$. Set $r_0=0$. For every $k\ge1$ define
$$
h_k=b(k-E(r_{k-1})),\qquad
r_k=k-E(r_{k-1})-T_{h_k}.
$$
All arguments are nonnegative, as proved below.

**Theorem.** Level $k$ consists of the terms in $[k!,(k+1)!)$. Just after its last term, the partial sum is exactly
$$
(k+1)!-1-r_k k!.
$$
The level has $h_k+L(r_{k-1})$ terms, each divisible by $(k-1)!$. The complete list of its terms, in increasing order, is
$$
j k! + q(k-1)!\qquad (1\le j\le h_k,\ 0\le q\le l_j),
$$
where $l_j=0$ after the triangular decomposition stops. For $k=1$ the level consists of 1. Consequently every term from the start of level $k+1$ onward is divisible by $k!$, whether or not level $k$ ended in an exact hit. The partial sums converge to $-1$ modulo every positive integer.

**Proof.** At the start of level $k\ge2$, the induction formula from the previous level says that all digits below position $k-1$ are saturated and position $k-1$ has remaining capacity $r=r_{k-1}$. All higher digits are zero. Carry-free addition can only increase digits. The first term is $k!$, as established by the preceding level's exit check below. For a given leading coefficient $j$, the greedy scan tries the lower digits $q=0,1,\ldots$. They consume cumulative lower capacity $T_q$. Thus the largest feasible inclusive endpoint, given remaining lower capacity $x_j$, is precisely $l_j$. After it, no larger lower digit with the same leading coefficient is admissible. When the next head is available its least term is $(j+1)k!$. Once the tail has been entirely consumed, each further head occurs just once. Head usage up to completion of group $h\ge d$ is $T_h+E(r)$. If $T_d+E(r)\le k$, all claimed terms fit, and head $h_k+1$ is unaffordable since $T_{h_k+1}+E(r)>k$. Every term below the next factorial with that or larger head is also unaffordable. The next factorial has a fresh digit and is feasible. The final unused capacity in position $k$ is exactly $r_k$. These computations prove the inductive statement, including the transition to the next level.

To justify the required inequality without assuming it, note that $x_{j+1}\le l_j\le T_{l_j}$, so $x_{j+1}\le x_j/2$. Summing by parts gives
$$
T_d\le E(r)\le\sum_j jT_{l_j}=\sum_j x_j\le2r.
$$
Whenever the previous level is valid, $r\le h_{k-1}\le\sqrt{2(k-1)}$. For $k\ge32$ this yields $T_d+E(r)\le4\sqrt{2(k-1)}\le k$. For $1\le k\le31$ the successive values of $r_k$ are
$$
0,1,1,0,2,0,1,1,2,1,0,2,0,4,1,0,2,0,4,1,5,0,2,0,4,1,5,0,1,1,2 .
$$
Direct substitution checks $T_d+E(r_{k-1})\le k$ in these steps (the accompanying verifier prints all 31 witnesses). The first level starts at the canonical empty state, takes 1, and exits to 2. This completes the induction. At the end of level $k$ the sum is $-1$ modulo $k!$, an equality preserved by all later terms. Finally each factorial-minus-one hit is necessarily at the end of its level: the next factorial is the next greedy term when all lower digits are saturated, and before a higher level starts its sum is below that higher factorial. Thus $r_k=0$ is an exact criterion. 

**Positions of factorials.** Let $N(K)$ count all terms strictly below $(K+1)!$. Then
$$
N(K)=\frac{2\sqrt2}{3}K^{3/2}+\frac{2^{15/4}}{15}K^{5/4}+O(K^{9/8}).
$$
Indeed $L(r)=\sqrt{2r}+O((r+1)^{1/4})$ since the first triangular subtraction leaves $O(\sqrt r)$ and its subsequent square roots sum to $O((r+1)^{1/4})$ by the geometric decrease of the residuals. Likewise $E(r)=O(\sqrt{r+1})$ by $l_j\le\sqrt{2x_j}$ and $x_j\le2^{1-j}r$. Hence $E(r_{k-1})=O(k^{1/4})$, and $h_k=\sqrt{2k}+O(1)$. It remains to sum $\sqrt{2r_k}$. Partition $k$ into triangular blocks $T_m\le k<T_{m+1}$. Outside the first $O(\sqrt m)$ positions in a block, subtracting $E(r_{k-1})=O(\sqrt m)$ leaves the same triangular block. There $r_k=k-T_m+O(\sqrt m)$, so replacing $\sqrt{2r_k}$ by $\sqrt{2(k-T_m)}$ costs $O(m^{1/4})$ per position. In the exceptional positions both square roots are $O(\sqrt m)$, costing $O(m)$ per block. The replacement thus costs $O(K^{9/8})$ in total, even for an incomplete last block. The same error covers all the $O((r_k+1)^{1/4})$ in $L$, as $r_k=O(\sqrt k)$. A full block contributes $\sum_{j=0}^m\sqrt{2j}=(2\sqrt2/3)m^{3/2}+O(\sqrt m)$ by integral comparison. Including or omitting the last block costs $O(K^{3/4})$. Summing to $\sqrt{2K}+O(1)$ gives $(4\sqrt2/15)(2K)^{5/4}$ with a further $O(K^{3/4})$ error, which yields the displayed coefficient. Replacing $r_{k-1}$ by $r_k$ in the sum changes just two endpoints. The leading term follows by the same integral comparison for $\sum_{k\le K}\sqrt{2k}$.
