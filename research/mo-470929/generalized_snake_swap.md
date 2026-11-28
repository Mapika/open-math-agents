# The Ehrhart difference at a change of direction

Let $P_-$ and $P_+$ be generalized snake posets of the same size. Their words differ by a suffix swap at two equal consecutive letters of the word for $P_+$, as in Theorem 4.19 of Lee, Vindas-Meléndez and Wang. The swap introducing the change of direction gives $P_-$. Write $L_P(x)=\Omega_P(x+1)$, where $\Omega$ counts weak order-preserving maps to $[t]=\{1,\ldots,t\}$. Reversal of an entire poset preserves this polynomial. [Source, Conjectures 5.2 and 5.3](https://arxiv.org/abs/2411.18695)

**Theorem.** If the word for $P_-$ is alternating, every coefficient of $L_{P_+}-L_{P_-}$ is nonnegative. Consequently the order polytope for each word with exactly one pair of equal consecutive letters has strictly positive Ehrhart coefficients. The length of the word and the location of the repeated pair are arbitrary.

The following formula applies to every oriented swap and explains the restriction used for the coefficient conclusion.

## A sum of weak order polynomials

Use ranks increasing from the top of the source's diagram towards the bottom; equivalently, work in its order dual. There is one element at either end and there are $n$ consecutive doubleton ranks, indexed $1,\ldots,n$. At each interface $i$ between doubleton ranks $i$ and $i+1$, three of the four pairs are comparabilities. Mark the unique missing pair. At an interior doubleton rank $i$ call it *split* when the marked pair from below and the marked pair to the next rank use different elements of rank $i$. The recursive definition in Section 2 of the source gives the doubletons $\{2i-1,2i\}$: the missing pair entering rank $i$ uses $2i$, and the missing pair leaving rank $i$ uses $2i$ when the two successive letters differ, and $2i-1$ when they agree. Thus a suffix swap changes the split status at a single interior rank $p$. It is split in $P_+$ and unsplit in $P_-$. The initial orientation does not affect the argument.

For $1\le l<p<r\le n$, include the interval $[l,r]$ if all its strictly interior ranks are split in $P_+$. Let $A_l$ and $B_r$ be the induced parts strictly before and strictly after these ranks, respectively, including the appropriate singleton end. Put $s=r-l+1$ and form the ordinal sum
$$
R_{l,r}=A_l\ \oplus\ \mathbf1\ \oplus\ ([2]\mathbin\times[s-1])\ \oplus\ \mathbf1\ \oplus\ B_r .
$$
An ordinal sum makes every element in each earlier part smaller than every element in each later part. Then
$$
L_{P_+}(x)-L_{P_-}(x)=\sum_{[l,r]}\Omega_{R_{l,r}}(x). \tag{1}
$$

To prove (1), consider the sorted values $a_i\le b_i$ at each doubleton rank in a weak map to $[t]$. Call interface $i$ overlapping if $a_{i+1}<b_i$. Every admissible choice has $a_i\le a_{i+1}$ and $b_i\le b_{i+1}$: each lower vertex has a successor and each upper vertex has a predecessor. At a nonoverlapping interface all four value inequalities hold. At an overlapping interface the larger value $b_i$ and smaller value $a_{i+1}$ must occupy the unique missing pair. Both ranks then have distinct values. The two weak monotonicities ensure the other three relations. These local conditions suffice because adjacent levels generate the order.

For a fixed array of sorted values, an isolated rank with unequal values and no overlapping interface incident to it has two possible orientations; equal values give one. At a rank incident with an overlap its orientation is forced. Two incident overlaps are compatible precisely when that rank is split: the incoming marked vertex must carry the smaller value and the outgoing marked vertex the larger. Consequently the number of maps with that array is the same for $P_+$ and $P_-$ unless both interfaces incident to $p$ overlap. In that case only $P_+$ contributes.

The latter maps have a unique maximal interval $[l,r]$ of ranks joined by consecutive overlapping interfaces and containing both interfaces at $p$. Its external interfaces, when present, are nonoverlapping. Every interior rank is split, and all orientations in this block are forced. The block conditions are
$$
a_l\le\cdots\le a_r,\qquad b_l\le\cdots\le b_r,
\qquad a_{i+1}<b_i\quad(l\le i<r).
$$
They imply $a_i<b_i$ at every rank of the block, including its endpoints. Leaving the $a_i$ and the prefix values unchanged, subtract one from the $b_i$ and all suffix values. The entire image now lies in $[t-1]$: $a_r<b_{r-1}\le t$, $b_l>a_{l+1}\ge1$, and the prefix and suffix are separated from the block. Inside it the strict inequalities become $a_{i+1}\le b_i-1$. Its minimum is $a_l$, its maximum is $b_r-1$, and the intervening two chains $a_{l+1},\ldots,a_r$ and $b_l-1,\ldots,b_{r-1}-1$ form the product $[2]\times[s-1]$ with its coordinatewise order. Outside, separation at the boundary gives exactly the ordinal-sum inequalities. Conversely, adding one back in the second chain, the last singleton and the suffix recovers precisely the same maximal overlapping interval and the unique forced orientations within it. This bijection gives (1) with $x=t-1$ for every $t\ge2$, hence identically as polynomials.

## One repeated pair

In the one-repeat case $p$ is the only split rank. The unique summand in (1) has $l=p-1$, $r=p+1$, $s=3$. Its central product $[2]\times[2]$ has just one incomparable pair. The prefix and suffix have the same induced order as the corresponding fragments of the alternating snake: within either fragment the missing adjacent pairs agree up to independently relabeling each rank. No path of comparisons between elements of a fragment can leave its interval of ranks and return. The alternating snake has forest incomparability graph, so the prefix and suffix do as well. Ordinal sums introduce no additional incomparable pairs. The forest theorem therefore gives coefficientwise nonnegativity of $\Omega_{R_{p-1,p+1}}(x)$. Adding this difference to the strictly positive alternating-snake Ehrhart polynomial proves the theorem. [Forest theorem and regular snake application](https://github.com/Mapika/open-math-agents/blob/e7602f296649102fbf8d8d3efe0ff64bdf0661e5/research/mo-470929/regular_snake_ehrhart_positivity.md)

For swaps in an arbitrary word, the integer pointwise comparison for nonnegative dilations also follows from the authors’ Theorem 4.19 by the nonnegative binomial-basis expansion. Formula (1) identifies the entire difference polynomial. Coefficientwise monotonicity would follow from coefficientwise nonnegativity of the indicated weak order polynomials. Longer rectangles and exterior pieces with further repeated letters can have cycles in their incomparability graphs.
