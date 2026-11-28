# Positive order polynomials of series-parallel posets of width two

**Theorem.** Let $P$ be a finite series-parallel poset of width at most two. Its weak order polynomial $\Omega_P(t)$ has nonnegative coefficients. If $P$ is nonempty and its comparability graph is connected, every coefficient in degrees one through $|P|$ is strictly positive. If it is nonempty and disconnected, it consists of two disjoint chains and its coefficients are strictly positive exactly in degrees two through $|P|$. In particular the order polytope has strictly positive Ehrhart coefficients.

This proves an unrestricted-size subcase of Ferroni, Morales and Panova's Conjecture 7.1. Their theorem for skew-shape cell posets and order-ideal induction are prior results. The argument below uses a classical positive linearization for matrix coefficients of the rotation group’s double cover, together with the ordinary order series of a poset. [Ferroni, Morales and Panova](https://doi.org/10.1112/plms.70204) · [Koornwinder's positive disk-polynomial linearization](https://doi.org/10.1112/jlms/s2-18.1.101)

## A positive product identity

Write $H_{a,b}(z)=\sum_i\binom ai\binom bi z^i$ for nonnegative integers $a,b$. Given pairs $(a_i,b_i)$, put $A=\sum a_i$, $B=\sum b_i$, $q=A+B$. There are nonnegative reals $p_k$ summing to one such that
$$
\prod_i H_{a_i,b_i}(z)=
\sum_{k=0}^{\min(A,B)} p_k (1-z)^k H_{A-k,B-k}(z).
$$

Here is a derivation that fixes the normalizations. Act on the binary forms of degree $a+b$ by substitution with a matrix of $\mathrm{SU}(2)$, using its invariant Hermitian inner product. Take the unit vector proportional to $X^aY^b$. The torus of diagonal matrices acts on it by weight $a-b$ (choosing the substitution convention accordingly). For the real rotation with first row $(c,s)$ and second row $(-s,c)$, $c^2+s^2=1$, its diagonal matrix coefficient is
$$
[X^aY^b](cX+sY)^a(-sX+cY)^b
=c^{a+b}H_{a,b}(-s^2/c^2)
$$
when $c\ne0$. Monomials of a fixed degree are orthogonal since their torus weights are distinct.

The product on a rotation is the diagonal coefficient of the tensor product at the tensor of the chosen unit vectors. Decompose the unitary tensor product into orthogonal irreducible summands. By the classical Clebsch–Gordan rule they are binary forms of degrees $q-2k$. Projection onto each summand preserves the weight $A-B$. Its weight space is zero unless $k\le\min(A,B)$, and otherwise has dimension one, spanned by the monomial of exponents $(A-k,B-k)$. Each projected vector therefore contributes its squared norm times the corresponding diagonal coefficient. Summing the squared norms for the same $k$ gives $p_k$ with sum one. Divide by $c^q$ and use $c^{-2}=1-z$ at $z=-s^2/c^2$. Equality on all negative $z$ proves the polynomial identity. This also follows from classical disk polynomial linearization at parameter zero. [Koornwinder, Kostenko and Teschl, Section 4](https://doi.org/10.1016/j.aim.2018.05.038)

## From the identity to order polynomials

A series-parallel poset is built from singletons by ordinal sums and disjoint unions. At width at most two every disjoint union of two nonempty posets has two chain summands, since widths add. Inductively flattening the ordinal sums therefore writes $P$ as an ordinal sum of blocks consisting of two disjoint chains, allowing empty chains to represent singletons. Conversely every such ordinal sum is series-parallel of width at most two. For the empty poset the polynomial is one.

For a poset of size $d$, let its order numerator be $h_P(z)$, so that $\sum_{t\ge1}\Omega_P(t)z^{t-1}=h_P(z)/(1-z)^{d+1}$. With a natural labeling the numerator counts linear extensions by descents. On two disjoint chains of lengths $a,b$, putting all labels of the first chain below those of the second turns a linear extension into a binary word. Its descents correspond to its second-to-first transitions. Choosing their positions among each letter's occurrences gives $\binom ai\binom bi$ words with $i$ descents (equivalently, choose the southeast corners of the associated lattice path). Thus the numerator is $H_{a,b}$. On ordinal sums the numerators multiply, since extensions concatenate with no descent at the join. [Stanley, *Two poset polytopes*](https://doi.org/10.1007/BF02187680)

Divide the product identity by $(1-z)^{q+1}$. The $k$th term is the order series of two disjoint chains of sizes $A-k,B-k$ capped by a chain of $k$ singleton elements, with coefficient $p_k$. Indeed this poset has the stated numerator and $q-k$ elements. Consequently $\Omega_P(t)$ is a convex combination of the weak order polynomials of these padded pairs. The reduction allows the degree to decrease.

For completeness, take two chains of lengths $a,b$ with $u$ singleton elements added in ordinal sum above or below them, and put $d=a+b+u>0$. If a chain is empty the entire poset is a chain, whose polynomial is $t(t+1)\cdots(t+d-1)/d!$. Otherwise expanding the order series in the binomial basis and taking its linear term gives
$$
d[t]\Omega(t)
=\sum_i (-1)^i\frac{\binom ai\binom bi}{\binom{d-1}i}
=\frac{\binom{d-1-b}a}{\binom{d-1}a}.
$$
The summands follow by expanding $\binom{t+d-1-i}{d}$ to first order. The final ratio is the probability that a uniform $a$-subset of $d-1$ positions avoids a fixed $b$-subset, by inclusion-exclusion. It is nonnegative and strictly positive if $u\ge1$. The class of padded pairs is closed under induced subposets. The linear-term criterion of Ferroni, Morales and Panova now gives nonnegativity in every degree. In detail, differentiating the order-ideal convolution $\Omega_P(x+y)=\sum_{I}\Omega_I(x)\Omega_{P\setminus I}(y)$ at $x=0$ expresses each $r[t^r]\Omega_P$ for $r\ge2$ as a sum of products of lower-degree coefficients on nonempty proper ideals and their complements. This proves the assertion by induction. It proves nonnegativity for the full convex combination.

## When coefficients vanish

Orient the blocks so $a_i\ge b_i$, and use nonempty blocks. Substituting $z=1$ and applying Vandermonde's identity gives $p_0=\prod_i\binom{a_i+b_i}{b_i}/\binom qB>0$. The term $k=0$ is the disjoint union of two chains, whose order polynomial is the product of their rising factorials divided by $A!B!$. If $B>0$ it contributes strictly positive coefficients in degrees $2,\ldots,q$. If $B=0$, the whole poset is a chain.

If $B>0$ and there are at least two blocks, $p_0<1$. The ratio counts the fraction of all $B$-subsets that take exactly $b_i$ positions in every block. Exchanging a selected position from a block with $b_i>0$ with an unselected position in another block gives a different profile, since every nonempty block has $a_i>0$. Some $p_k$ with $k>0$ is therefore positive, and its padded-pair polynomial has strictly positive linear term. Such an ordinal sum is connected. For a single block with both chains nonempty the polynomial has zero linear term, as its product formula shows. Finally the Ehrhart polynomial is $\Omega_P(t+1)$, giving strict positivity in all degrees including the constant.

## Prior work and scope

Brandon Li and Rayan A. Rahmani disproved the unrestricted width-two conjecture. Their 43-element poset has weak linear coefficient $-2098/3179576907$. Li and Rahmani previously proved series-parallel nonnegativity and characterized the strict linear coefficient. Their proof also uses a representation-theoretic product decomposition. [Li and Rahmani, paper and verification code](https://github.com/brandonlign/width-two/tree/d0dce5cb6e2caa4a7475045b9472321db230f641)
