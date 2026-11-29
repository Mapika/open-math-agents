# The single opportunity for an exact hit in each triangular block

Use the scalar recurrence in the accompanying note on [Sigrist's sequence](https://oeis.org/A279732), with $T_m=m(m+1)/2$, head $h_k$ and residual $r_k$. An exact hit at level $k$ means that the last partial sum on that level equals $(k+1)!-1$.

**Proposition.** For every sufficiently large $m$ there is an integer $s_m$ such that, for $0\le j\le m$,
$$
h_{T_m+j}=\begin{cases}m-1&j<s_m,\\m&j\ge s_m.\end{cases}
$$
It satisfies
$$
s_m=\sqrt{2m}+O(m^{1/4}),\qquad
0\le r_{T_m+s_m}=O(m^{1/4}).
$$
The switch level is the only possible exact hit in the block. Consequently there are at most $\sqrt{2K}+O(1)$ exact hit levels up to $K$, and at least one level with $r_k=O(k^{1/8})$ in every sufficiently large triangular block. Equivalently, even at the switch, the additive gap to the next factorial is $r_k k!+1$, and the relative gap is $O(k^{-7/8})$.

**Proof.** The first triangular digit of $r$ is $\sqrt{2r}+O(1)$; the remaining residual is $O(\sqrt{r+1})$. Since successive residuals decrease by at least a factor two, summing their square roots with the weights $2,3,\ldots$ yields
$$
E(r)=\sqrt{2r}+O((r+1)^{1/4}).
$$
Throughout $k=T_m+j$, the recurrence and $r_{k-1}\le\sqrt{2(k-1)}$ give $E(r_{k-1})=O(\sqrt m)$ uniformly. Therefore only $h_k=m-1,m$ are possible, and $h_k=m$ exactly when $j\ge E(r_{k-1})$. In particular $h_k=m$ whenever $j\ge C\sqrt m$, for a fixed large $C$. Applying this same observation in the preceding block at its final position gives $r_{T_m-1}=m-1-O(\sqrt m)$.

Let $s_m$ be the first position with $h_k=m$. At positions $j\le s_m$ one has $r_{k-1}=m+O(\sqrt m)$. This follows from the preceding paragraph if $j=0$; otherwise the previous head is $m-1$, whence
$r_{k-1}=m+j-1-E(r_{k-2})$ and $j=O(\sqrt m)$. Thus, until the switch and at the switch itself,
$$
E(r_{k-1})=\sqrt{2m}+O(m^{1/4}).
$$
In particular $s_m>0$ for large $m$. The switch test at $s_m$ gives the lower bound on $s_m$; its failure at $s_m-1$ gives the upper bound. The residual at the switch is $s_m-E(r_{k-1})$, giving the claimed estimate.

After the switch, if the previous head is $m$ then $r_{k-1}\le j-1$. Hence $E(r_{k-1})=O(\sqrt j)<j$ for all sufficiently large $j$. As $s_m\to\infty$, induction shows every subsequent head in the block equals $m$ and its residual is strictly positive. Before the switch $r_k=m+j-E(r_{k-1})=m-O(\sqrt m)>0$. The count follows from the number of triangular blocks through $K$. These bounds leave open whether the first overshoot $s_m-E(r_{T_m+s_m-1})$ vanishes infinitely often.
