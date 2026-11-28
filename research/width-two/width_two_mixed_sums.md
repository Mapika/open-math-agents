# Weak order polynomials of ordinal sums of snakes and pairs of chains

**Theorem.** Let a finite poset be an ordinal sum of blocks of the following types.

- A disjoint union of two chains of arbitrary lengths, either of which may be zero.
- A generalized snake of Lee, Vindas-Meléndez and Wang, with either, both, or neither of its singleton endpoints deleted.

For a nonempty such poset $P$, the coefficients of its weak order polynomial $\Omega_P(x)$ in degrees $2,\ldots,|P|$ are strictly positive. Its constant term is zero. Its linear coefficient is positive exactly when its comparability graph is connected. The order polytope has strictly positive Ehrhart coefficients in all degrees. The empty poset has polynomial one.

This gives a subcase of Ferroni, Morales and Panova's Conjecture 7.1 allowing an unbounded number of unequal chain pairs and generalized snakes in any order. The proof uses the positive product formula for paired-chain numerators and the Jacobi expansion for individual generalized snakes. Braun and Jal previously observed the ordinal-sum construction for width-two distributive lattices and proved real-rootedness of the numerators of individual generalized snakes. Their conclusion concerns a different polynomial. [Conjecture 7.1](https://doi.org/10.1112/plms.70204) · [Generalized snake posets](https://doi.org/10.1016/j.disc.2026.115072) · [Braun and Jal](https://arxiv.org/abs/2607.00922)

## A computable criterion for two-chain partitions

Fix a partition of a nonempty poset $P$ into chains of lengths $A,B$, allowing an empty chain. Put $d=A+B$ and $m=\min(A,B)$. Define
$$
H_{a,b}(z)=\sum_i {a\choose i}{b\choose i}z^i,
\qquad
E_k^{A,B}(z)=(1-z)^k H_{A-k,B-k}(z)\quad(0\le k\le m).
$$
Write $h_P$ for the order-polytope numerator, so $h_P(z)/(1-z)^{d+1}=\sum_{x\ge1}\Omega_P(x)z^{x-1}$. Its degree is at most $m$: the order-polytope codegree is one larger than the length of a longest chain (strict maps to the interior levels), so its numerator degree is $d$ minus that chain length. Equivalently, the strict order polynomial at $q-1$ counts the interior lattice points in the $q$th dilate, giving the same bound by Ehrhart reciprocity.

The $E_k^{A,B}$ form a basis of polynomials of degree at most $m$, since their orders of vanishing at $z=1$ are distinct. Obtain weights $w_k$ by successive evaluation: start with $f_0=h_P$ and set
$$
w_k=\frac{f_k(1)}{\binom{d-2k}{A-k}},\qquad
f_{k+1}(z)=\frac{f_k(z)-w_kH_{A-k,B-k}(z)}{1-z}.
$$
Thus $h_P=\sum_k w_k E_k^{A,B}$. All weights sum to one by evaluation at zero. The signed arithmetic here is exact and rational.

**Criterion.** If all $w_k\ge0$, then the coefficient and strictness conclusions of the theorem hold for $P$. The condition is closed under ordinal sums when the two chains from each partition are concatenated in their respective slots.

Indeed, dividing $E_k^{A,B}$ by $(1-z)^{d+1}$ gives the order series of two disjoint chains of lengths $A-k,B-k$ with a chain of $k$ singletons placed above both. This poset has $d-k$ elements. Its order polynomial has nonnegative coefficients, and if $k>0$ its linear coefficient is strictly positive, by the padded-pair lemma in the [series-parallel proof](https://github.com/Mapika/open-math-agents/blob/12126321d30334947c30bfaa16e5552d1cd2bdd3/research/width-two/width_two_series_parallel.md). For instance, for lengths $a,b>0$ and $u$ singletons, the linear coefficient is
$$
\frac{1}{a+b+u}\frac{\binom{a+u-1}{a}}{\binom{a+b+u-1}{a}}.
$$
The case of an empty chain is the usual rising factorial. The tested polynomial is a convex combination of these order polynomials.

At $z=1$ the surviving weight is $w_0=e(P)/\binom dA>0$, where $e(P)$ counts linear extensions. Its term is the unpadded pair and has positive coefficients throughout degrees two through $d$ if both chains are nonempty. If either chain is empty, $P$ is a chain and all its positive-degree coefficients are positive. For two nonempty chains, $w_0=1$ exactly when every shuffle of the chains is legal. Every cross-chain comparability forbids at least one shuffle, and a single such comparability connects the two chains in the comparability graph. Thus a connected poset has $w_0<1$ and some $k>0$ supplies a positive linear term. Two disjoint chains have zero linear term by the product of their two rising factorials. Finally, translation $x\mapsto x+1$ gives the asserted Ehrhart coefficients.

For closure, order numerators multiply on ordinal sums: label naturally in summand order, and descents of concatenated linear extensions add. For pairs $(a_i,b_i)$ put $a=\sum a_i$ and $b=\sum b_i$. The classical positive product identity gives
$$
\prod_i H_{a_i,b_i}(z)=\sum_\ell p_\ell(1-z)^\ell H_{a-\ell,b-\ell}(z),\qquad p_\ell\ge0.
$$
It follows by projecting a tensor product of weight vectors in unitary $\mathrm{SU}(2)$ representations; each $p_\ell$ is a sum of squared projection norms. A derivation with this normalization is in the [series-parallel manuscript](https://github.com/Mapika/open-math-agents/blob/12126321d30334947c30bfaa16e5552d1cd2bdd3/research/width-two/width_two_series_parallel.md). In multiplying basis elements $E_{k_i}^{A_i,B_i}$, factor out $(1-z)^{\sum k_i}$ and apply this product identity. Every term is $E_{\ell+\sum k_i}^{\sum A_i,\sum B_i}$ with a nonnegative weight. This proves closure, including cases in which a reduced pair is empty. [Classical disk-polynomial product formula](https://doi.org/10.1112/jlms/s2-18.1.101)

The weight criterion is sufficient and can fail even on a positive example. Take chains $a_1<a_2<a_3$ and $b_1<b_2$, adding the single cross relation $a_1<b_2$. Label the first chain below the second. Exactly one shuffle, $b_1 b_2 a_1 a_2 a_3$, is forbidden, so $h=H_{3,2}-z=1+5z+3z^2$. Its three weights in this partition are $9/10,-1/15,1/6$. Its weak order polynomial nevertheless has positive coefficients in all positive degrees, as direct binomial expansion shows.

## Snake interiors in the same basis

A generalized snake with $n$ doubleton ranks has $2n+2$ elements, counting its two endpoints. The $2n$ interior vertices are partitioned into two chains of length $n$: consecutive doubleton ranks have three of four possible cover edges, which admit a perfect matching across each junction. Its numerator $h$ is unchanged by deleting the two singleton endpoints, since a singleton contributes numerator one to an ordinal sum.

The [Jacobi expansion for generalized snakes](https://github.com/Mapika/open-math-agents/blob/562ece1ea25358fcfb6269f1e8008ccef07b378b/research/mo-470929/generalized_snake_swap_positivity.md) proves that
$$
F(v)=\left(\frac{v+1}{2}\right)^n h\left(\frac{v-1}{v+1}\right)
$$
has nonnegative coefficients in the normalized Gegenbauer polynomials $C_j^{3/2}(v)/C_j^{3/2}(1)$. Let $P_j$ denote ordinary Legendre polynomials. For $G=(1-2vt+t^2)^{-1/2}=\sum P_j(v)t^j$ one has
$$
2t\partial_tG+G=(1-t^2)(1-2vt+t^2)^{-3/2}.
$$
Comparing coefficients gives $C_j^{3/2}=\sum_{i=j,j-2,\ldots\ge0}(2i+1)P_i$. The normalizing constants are positive. Hence $F$ is a nonnegative combination of $P_i$ with $0\le i\le n$.

The binomial formula for the Legendre polynomial gives
$$
(1-z)^i P_i\left(\frac{1+z}{1-z}\right)=\sum_s\binom is^2 z^s=H_{i,i}(z).
$$
Undoing the transform turns a $P_i$ term into $(1-z)^{n-i}H_{i,i}=E_{n-i}^{n,n}$. This proves the weight test for an uncapped snake. Restore any retained endpoints as singleton ordinal summands. A pair of disjoint chains already has numerator $H_{a,b}$, being enumerated by descents in binary shuffles. Closure now proves the theorem for any sequence of the stated blocks.

For example, take a snake with two doubleton ranks, add two disjoint chains of lengths $p>q\ge6$ above it in ordinal sum, and then add a maximum. The two middle ranks of the snake induce a four-vertex path in the comparability graph, excluding series-parallel posets. The interval from the snake maximum to the final maximum has maximal chains of unequal lengths, whereas every interval in a skew-shape cell poset is a rectangle. The incomparability graph contains $K_{p,q}$, and every partition into two chains assigns the two sides to different chains. Thus both chain lengths and the number of independent cycles can grow. This family also illustrates why positivity for the individual summands alone does not give the mixed conclusion: the numerators multiply, while the ordinary weak order polynomials generally do not.

## Finite distributive lattices of width two

**Corollary.** For every finite nonempty distributive lattice of width at most two, the weak order polynomial has strictly positive coefficients in all degrees from one through the size of the lattice. This includes every finite modular lattice of width at most two, since a modular nondistributive lattice contains a three-element antichain in a diamond sublattice.

Here is a direct account of the decomposition. Represent the lattice as the ideals of a finite poset, ordered by inclusion and ranked by cardinality. Every rank contains either one or two ideals. A singleton rank separates the lower and upper ranks in ordinal sum: any ideal can be extended or shortened along a saturated chain to that rank. Split off all singleton ranks, including the minimum and maximum. In each remaining nonempty run every rank is a doubleton.

At its first rank the two ideals cover the same singleton ideal, so they differ by exchanging a single element. Whenever two ideals of size $r$ differ by one exchange, their union has size $r+1$ and covers both. If the next rank is also a doubleton, its other ideal covers at least one of the two, and cannot cover both since it would then equal their union. Thus the two ideals at the next rank cover a common ideal, differ by one exchange, and the two consecutive ranks have exactly three covers between them. This proves the description throughout the run. Choose the perfect matching of these three covers successively to label the two chains of the strip. At each junction the third edge is one of the two possible cross edges, exactly the two letter choices in the uncapped generalized-snake definition. Thus each run is a snake interior. A one-element lattice is already a chain. The mixed theorem now applies, and the minimum makes the comparability graph connected.

Lee, Vindas-Meléndez and Wang explicitly point out this reduction for distributive lattices with at most two elements per rank, building on Stanley’s structural description. A characterization also follows from Higashitani, Matsushita and Tani's Theorem 1.1 on ordinally irreducible posets under Birkhoff representation. For this special class, the earlier Jacobi result alone already gives the coefficient assertion after the decomposition: the Jacobi-positive numerators multiply after transformation, and the minimum and maximum provide the two extra dimensions required by its positivity criterion (the one-element case is immediate). [Stanley, Section 3](https://arxiv.org/abs/1208.3540) · [Lee–Vindas-Meléndez–Wang, introduction](https://doi.org/10.1016/j.disc.2026.115072) · [Higashitani, Matsushita and Tani](https://arxiv.org/abs/2501.05720) · [Braun–Jal's uncapped word convention and ordinal-sum observation](https://arxiv.org/html/2607.00922v1#S2.SS2) · [Earlier Jacobi criterion](https://github.com/Mapika/open-math-agents/blob/562ece1ea25358fcfb6269f1e8008ccef07b378b/research/mo-470929/generalized_snake_swap_positivity.md)

[Exact checks from source posets and their order ideals](width_two_mixed_sums.py)

## Prior work and scope

Brandon Li and Rayan A. Rahmani disproved the unrestricted width-two conjecture. Their 43-element poset has weak linear coefficient $-2098/3179576907$. Their positive results include series-parallel posets and posets with pseudoforest incomparability graphs. The mixed ordinal-sum theorem below allows blocks formed from generalized snakes together with unequal chain pairs. [Li and Rahmani, paper and verification code](https://github.com/brandonlign/width-two/tree/d0dce5cb6e2caa4a7475045b9472321db230f641)
