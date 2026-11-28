# Positive order polynomials of width-two posets with forest cover graphs

**Theorem.** Let a nonempty finite poset of width at most two have a forest as its undirected cover graph. If the poset is connected, its weak order polynomial has strictly positive coefficients in all degrees from one through its size. If disconnected, it is a union of two nonempty chains, and the positive degrees are exactly two through its size. In both cases its order polytope has strictly positive Ehrhart coefficients. The empty poset has polynomial one.

The forest hypothesis is sharp by number of cycles. Li and Rahmani already disproved Ferroni, Morales and Panova's unrestricted Conjecture 7.1. Their 43-element example has two saturated chains of lengths 22 and 21, and precisely two additional cover edges, from the first element of the first chain to the seventeenth of the second, and from the thirteenth of the first to the eighteenth of the second. The two cross relations go in the same direction and neither implies the other. Thus its connected cover graph has 43 edges and exactly one independent cycle. Their linear coefficient is $-2098/3179576907$. They also proved positivity for width-two posets whose *incomparability* graphs are pseudoforests, and for series-parallel posets of width two, used below. [Li–Rahmani, paper and exact checks](https://github.com/brandonlign/width-two) · [Original question, Conjecture 7.1](https://doi.org/10.1112/plms.70204)

## Two chains with one additional relation

Write $\Omega_P(t)$ for the number of weakly increasing maps from $P$ to $[t]$, extended polynomially in $t$. Take two chains with a marked element on each, $A_*<B_*$ the only generating relation between chains. For the first chain let $a,b$ count the elements strictly before and after its marked element. Define $c,d$ likewise for the second. All four parameters may vanish independently. Then
$$
[t]\Omega_{a,b,c,d}(t)
=\binom{a+b}{a}\binom{c+d}{c}
\frac{(a+d+1)!\,(b+c)!}{(a+b+c+d+2)!}.
\tag{1}
$$

To prove (1), introduce $A=(1-x)^{-1},B=(1-y)^{-1},C=(1-u)^{-1},D=(1-v)^{-1}$, with $x,y,u,v$ marking $a,b,c,d$ respectively. When the marked elements take values $i\le j$ in $[t]$, weak sequences before and after each of them have generating function
$$
A^i B^{t-i+1} C^j D^{t-j+1}.
$$
In fact, a weak sequence taking values in a set of $k$ ordered values has length generating function $(1-x)^{-k}$. Summing over $i,j$ and writing $p=i-1,q=j-i,r=t-j$ gives for positive integer $t$
$$
\sum_{a,b,c,d\ge0} \Omega_{a,b,c,d}(t)x^ay^bu^cv^d
=ABCD\sum_{p+q+r=t-1} X^p Y^q Z^r,\qquad (X,Y,Z)=(AC,BC,BD).
$$

The sum is the second divided difference of $w^{t+1}$ at $X,Y,Z$. The polynomial identity follows on monomials from two applications of the difference of powers formula, and extends continuously to repeated nodes. Extracting the linear term in $t$ therefore gives $ABCD$ times the divided difference of $w\log w$. To justify the extraction coefficientwise, expand $(1+h)^{t+1}$ in powers of $h$ about zero. The second divided difference of $h^k$ is zero for $k<2$ and otherwise homogeneous of degree $k-2$ in $X-1,Y-1,Z-1$. For each fixed total degree in $x,y,u,v$, only finitely many binomial polynomials in $t$ occur. Equality at all positive integers identifies the order polynomial in that coefficient.

At positive real nodes, the second divided difference of $w\log w$ equals
$$
\int_0^\infty \frac{s\,ds}{(s+X)(s+Y)(s+Z)}.
$$
Indeed, use $w\log w=\int_0^\infty (w/(1+s)-w/(w+s))\,ds$. The affine terms have zero second difference, and the second difference of $1/(w+s)$ is the reciprocal of the product of the three denominators. Substitute $s=Yz/(1-z)$ and multiply by $ABCD$. The generating function for the linear coefficients becomes
$$
\begin{aligned}
ABCD\int_0^1\frac{Y z\,dz}{((1-z)X+zY)((1-z)Z+zY)}
&=\int_0^1\frac{z\,dz}
{(1-zx-(1-z)y)(1-(1-z)u-zv)} .
\end{aligned}
$$
For variables of sufficiently small absolute value both geometric expansions converge uniformly on $[0,1]$. The coefficient of $x^ay^bu^cv^d$ is $\binom{a+b}{a}\binom{c+d}{c}\int_0^1 z^{a+d+1}(1-z)^{b+c}\,dz$. The integer beta integral proves (1).

For example, take $a=b=c=d=L\ge6$. The two marked elements, one successor of $A_*$ and one predecessor of $B_*$ induce the four-element $N$, so this poset is outside the series-parallel class. Its incomparability graph is connected: every element strictly after $A_*$ is incomparable with the entire second chain, and every other element of the first chain is incomparable with the elements strictly before $B_*$. It contains $K_{L,L}$, forcing both parts of any two-chain partition to have at least $L$ elements. Connected incomparability excludes every nontrivial ordinal-sum decomposition. The two original chains are maximal of length $2L+1$, while the maximal chain passing through both marks has length $2L+2$. Thus it is also outside the earlier mixed-sum class, whose individual generalized snakes, including endpoint-deleted versions, are pure. [Mixed ordinal sums](https://github.com/Mapika/open-math-agents/blob/863d3e4a47da65b42c15c43aefdb30d481720ab6/research/width-two/width_two_mixed_sums.md)

## Classification of the connected case

Suppose first that the cover graph is a tree. If it has an element $v$ comparable to every element, the ideal consisting of $v$ and everything below it is a tree rooted at its maximum $v$. Every other vertex has a unique upward cover within this ideal, since two upward paths to $v$ would make an undirected cycle. The ideal is a union of the paths from its minimal elements to $v$. It has at most two minimal elements by the width bound. Such paths merge into a common terminal chain, so the strict lower set is an ordinal sum of two disjoint chains and a chain, allowing empty pieces. Dually the strict upper set is a chain followed by two disjoint chains. The full poset is therefore series-parallel. Its linear coefficient is positive by the width-two series-parallel theorem. [Li–Rahmani](https://github.com/brandonlign/width-two/blob/main/paper/main.pdf) · [Independent series-parallel argument](https://github.com/Mapika/open-math-agents/blob/1cfc55c8c2cc827d9536e76f9877586feeb0f61e/research/width-two/width_two_series_parallel.md)

Otherwise, partition the poset into two nonempty chains by Dilworth's theorem. Consecutive members of either chain are adjacent in the cover graph. Indeed, any element strictly between them would belong to the other chain, and would be comparable to every element of both chains. If the poset has $N$ elements, these internal cover edges account for $N-2$ of the tree's $N-1$ edges. The sole remaining edge connects the chains. Interchanging their names gives precisely the one-relation case, whose linear coefficient is positive by (1). This proves linear positivity for all connected members.

For a disconnected nonempty poset of width at most two, the widths of the components add. Thus it consists of two nonempty chains, and its order polynomial is the product of their rising factorials divided by their size factorials. Its coefficient support follows immediately.

## Higher coefficients

An ideal and its complementary filter are convex, so each has the induced cover graph on its vertices and again belongs to the forest class. Splitting a weak map at a value gives the order-ideal convolution $\Omega_P(x+y)=\sum_{I}\Omega_I(x)\Omega_{P\setminus I}(y)$. For $k\ge2$, the coefficient of $x y^{k-1}$ gives $k[t^k]\Omega_P(t)$ as a sum of products of lower-degree coefficients on nonempty proper ideals and their complements. The linear result therefore proves nonnegativity in every degree by induction on size. [Ferroni–Morales–Panova, Theorem 3.4](https://doi.org/10.1112/plms.70204)

For strictness on a tree of size at least two, take a leaf. It is minimal or maximal because it has a single neighbor. Removing it leaves a connected convex poset whose cover graph is a tree. Split at the singleton ideal if the leaf is minimal, or at the singleton filter if it is maximal, extracting $x^{k-1}y$ in the latter case. The singleton contributes one and the remaining tree has strictly positive coefficient in degree $k-1$ by induction. This supplies a strictly positive summand for each $2\le k\le |P|$. The singleton starts the induction. Translation by one, $\mathrm{Ehr}_{\mathcal O(P)}(t)=\Omega_P(t+1)$, proves the Ehrhart statement.
