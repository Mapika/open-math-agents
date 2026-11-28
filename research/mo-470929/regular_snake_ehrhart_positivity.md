# Ehrhart positivity for regular snake order polytopes

**Theorem.** If the incomparability graph of a finite poset $P$ is a forest, its weak order polynomial $\Omega_P(t)$ has nonnegative coefficients. For nonempty $P$, its order polytope has strictly positive Ehrhart coefficients in all degrees from zero to $|P|$.

This proves the strict Stirling–Delannoy inequality asked by Zhi Wang, including every $n\ge1$ and $0\le m\le 2n+2$. It proves the regular-snake case of Lee, Vindas-Meléndez and Wang's Conjecture 5.2. [Wang's question](https://mathoverflow.net/questions/470929) · [Lee, Vindas-Meléndez and Wang, Theorem 4.8 and Conjecture 5.2](https://doi.org/10.1016/j.disc.2026.115072)

## The linear coefficient

Let $q=|P|\ge1$. Write $h_i$ for the ordinary descent numbers of the linear extensions under a natural labeling. Stanley's formula for weakly order-preserving maps to $\{1,\ldots,t\}$ gives
$$
\Omega_P(t)=\sum_{i=0}^{q-1} h_i {t+q-1-i\choose q}.
$$
The numerator of the $i$th binomial is $\prod_{j=-i}^{q-1-i}(t+j)$. Its coefficient of $t$ is the product of its nonzero constant factors, so
$$
[t]\Omega_P(t)=\frac1q\sum_{i=0}^{q-1}(-1)^i\frac{h_i}{\binom{q-1}i}. \tag{1}
$$

A forest has no triangle, so $P$ has width at most two. For width two, Alexandersson and Jal identify the descent polynomial with the generating polynomial of non-nesting rook placements on the associated skew board. A placement counted by $h_i$ is a subset of $i$ cells satisfying the rook and non-nesting restrictions. Removing cells preserves both restrictions. Furthermore the board has one cell for each incomparable pair. Equivalently its number of cells is $h_1$; the number of ideals of a width-two poset is $1+q+e$, where $e$ is the number of incomparable pairs, by taking maximal elements. The same number is $\Omega_P(2)=q+1+h_1$ when $q\ge2$. For a chain the board is empty and $h_0=1$ is its only nonzero entry. [Alexandersson and Jal, Theorem 5.4, Lemma 5.6 and Remark 5.7](https://arxiv.org/html/2410.00127) · [Ferroni et al., Section 7.1](https://doi.org/10.1112/plms.70204)

There is also a direct verification of downward closure. In a linear extension, record the ordered pairs of elements at adjacent descents. Descents are incomparable pairs. Two descents cannot overlap, since three consecutive decreasing labels would form a three-element antichain. For each recorded pair $(u,v)$ with label $u>v$, any third element is comparable to at least one of $u,v$. That comparison forces which side of the adjacent pair it occupies. Consequently the positions of all recorded blocks relative to each other and the gap containing each remaining element are determined by the recorded pairs. Within each gap, the labels increase. Thus the recording is injective. To realize any subset of the recorded pairs, retain just those blocks and sort the intervening gaps increasingly. A natural labeling makes the result a linear extension. Every element before a retained block is smaller in label than its first member $u$, since it precedes one of the two members to which it is comparable. Every element after it has label larger than $v$ for the same reason. Thus sorting introduces no boundary descent, and the retained pairs are precisely the new descents. This proves directly that the descent numbers are face counts of a downward-closed family on the incomparable pairs.

The forest has $e\le q-1$ edges. Enlarge the set of available cell labels to $q-1$ labels by adding unused labels. Double-counting pairs consisting of a placement of size $i+1$ and one of its size-$i$ subplacements gives
$$
(i+1)h_{i+1}\le(q-1-i)h_i\qquad(0\le i<q-1).
$$
Each size-$i$ placement has at most $q-1-i$ possible one-cell extensions. Consequently the normalized terms $h_i/\binom{q-1}i$ in (1) are nonnegative and nonincreasing. Grouping consecutive pairs in the alternating sum, and retaining its final nonnegative term if needed, proves $[t]\Omega_P(t)\ge0$. This includes the singleton, for which (1) equals one.

## All coefficients

For nonnegative integers $s,t$, a weakly order-preserving map to $\{1,\ldots,s+t\}$ selects the ideal $I$ mapped into the first $s$ values. The restrictions to $I$ and $P\setminus I$ vary independently. Hence as a polynomial identity
$$
\Omega_P(s+t)=\sum_{I\text{ ideal of }P}\Omega_I(s)\Omega_{P\setminus I}(t).
$$
The empty poset contributes the polynomial $1$. This is the coproduct argument of Ferroni et al. Both induced subposets inherit a forest incomparability graph. Induct on $q$, treating degrees zero and one by $\Omega_P(0)=0$ for $P\ne\varnothing$ and by (1). For $2\le r\le q$ extract $s t^{r-1}$:
$$
r[t^r]\Omega_P(t)=\sum_{\varnothing\ne I\subsetneq P\text{ ideal}} [s]\Omega_I(s)\,[t^{r-1}]\Omega_{P\setminus I}(t)\ge0.
$$
Finally the Ehrhart polynomial of the order polytope is $L_P(x)=\Omega_P(x+1)$. Its leading coefficient is the positive number of linear extensions divided by $q!$, by Stanley's formula. Translating that top term alone gives a positive contribution in every degree from zero through $q$, while every other contribution is nonnegative. [Ferroni, Morales and Panova, Theorem 3.4](https://doi.org/10.1112/plms.70204)

## The regular snake

Use the alternating word of length $n-1$ from Lee, Vindas-Meléndez and Wang. Their recursive definition gives a width-two lattice with a least and a greatest element and $n$ intervening ranks of two elements each. Indeed the initial diamond has one doubleton rank. Each recursive step places one new element at the old minimum's rank and adds a new minimum immediately below these two. Thus $q=2n+2=d$.

There are $n$ incomparable pairs within the doubleton ranks. There is also at least one incomparable pair between each two consecutive doubleton ranks. Otherwise both upper elements would be minimal common upper bounds of the lower pair, contradicting the existence of its join. These give at least $2n-1$ distinct edges in the incomparability graph. Theorem 4.8 identifies the $h^*$-polynomial, which is the descent polynomial, as $\sum_{i=0}^n D(n-i,i)z^i$. In particular the total number of incomparable pairs is $h_1=D(n-1,1)=2n-1$. Thus the edges just listed exhaust the graph. Its nonisolated part joins $n$ disjoint two-vertex edges in rank order with one bridge at each interface. It is a tree, also for $n=1$. The extremal elements are isolated. [Lee, Vindas-Meléndez and Wang, Section 2 and Theorem 4.8](https://arxiv.org/abs/2411.18695)

Using the same $h^*$-polynomial in the Ehrhart binomial expansion gives
$$
L_P(x)=\sum_{i=0}^n D(n-i,i) {x+d-i\choose d}.
$$
By the definition of the signed Stirling numbers of the first kind, $d!{x+d-i\choose d}=\sum_{j=0}^d s(d,j)(x+d-i)^j$. Therefore the displayed sum in Wang's question equals $(d-1)!\,[x^m]L_P(x)$. Both factors are strictly positive throughout the requested range.

## The complement zigzag

Ferroni, Morales and Panova verified nonnegativity of the weak order polynomial of the complement zigzag through 200 elements. The forest theorem proves this for every size. The defining relations compare indices differing by two or three in increasing order. Every larger difference is a sum of twos and threes, while consecutive indices are incomparable. Thus the incomparability graph is a path. [Ferroni, Morales and Panova, Remark 7.3](https://arxiv.org/abs/2503.16403)

[Exact coefficient check](regular_snake_ehrhart_positivity.py)

## Prior work and scope

Brandon Li and Rayan A. Rahmani disproved the unrestricted width-two conjecture. Their 43-element poset has weak linear coefficient $-2098/3179576907$. Li and Rahmani’s earlier theorem for width-two posets with pseudoforest incomparability graphs implies the forest positivity theorem used here and, with the regular-snake identification below, its positivity consequence. [Li and Rahmani, paper and verification code](https://github.com/brandonlign/width-two/tree/d0dce5cb6e2caa4a7475045b9472321db230f641)
