# Order-polynomial positivity for pseudoforest incomparability graphs

Let P be a finite poset of width at most two. If every connected component of its incomparability graph has at most one cycle, its weak order polynomial has nonnegative coefficients. Its order polytope has strictly positive Ehrhart coefficients. This extends the forest case to arbitrarily many vertex-disjoint cyclic components, with arbitrarily large trees attached. It gives an infinite subcase of Ferroni, Morales and Panova's Conjecture 7.1. [Conjecture and order-ideal induction](https://arxiv.org/abs/2503.16403) · [Forest case](https://github.com/Mapika/open-math-agents/blob/e7602f296649102fbf8d8d3efe0ff64bdf0661e5/research/mo-470929/regular_snake_ehrhart_positivity.md)

Write q for the number of elements and e for the number of incomparable pairs. Decompose the poset into two chains in increasing order. In the board whose rows and columns are those elements, mark the incomparable pairs. Write h_i for the number of ways to choose i marked cells in strictly increasing row and column order, with h₀=1. These are the descent numbers of the naturally labeled poset by the width-two nonnesting rook correspondence. They count the faces of a downward-closed family of sets of marked cells, called placements below. Stanley's order-polynomial formula gives
$$
q[t]\Omega_P(t)=\sum_{i=0}^{q-1}(-1)^i a_i,\qquad
a_i=h_i/\binom{q-1}{i}.
$$
For example, the signed numerator arises by extracting the linear coefficient of the binomial polynomial $\binom{t+q-1-i}{q}$. The singleton has order polynomial t. [Rook model, Theorem 5.4 and Lemma 5.6](https://arxiv.org/abs/2410.00127)

If e ≤ q−1, every i-placement has at most q−1−i one-cell extensions. Double-counting inclusions shows that the aᵢ are nonincreasing, so the alternating sum is nonnegative. A pseudoforest has e ≤ q. Only e=q requires an additional argument. Then every connected component has precisely one cycle.

## The core and the alternating tail

Two disjoint marked cells with reversed column order force the other two corners of their rectangle to be marked. Indeed, writing the crossing pairs as $(u_i,v_l),(u_j,v_k)$ with i<j and k<l, either comparison between $u_i$ and $v_k$ contradicts one of the given incomparabilities by transitivity; the same reasoning applies to $u_j,v_l$. In each cycle take its smallest row and its two column neighbors k<l. The other cycle neighbor of k lies in a later row, so the four corners just described form a 4-cycle. By unicyclicity this is the unique cycle in the component. In particular a pendant edge can conflict with another cell only by sharing its row or column. Here two cells *conflict* when they cannot occur in the same placement.

Orient each cycle cyclically and all tree edges toward it, so every vertex has exactly one outgoing edge. In any nonempty placement, choose an edge and look at the outgoing edge at its head. This is a different edge and conflicts with the chosen one. Thus at least one of the q−i cells outside an i-placement is unavailable. Double-counting again gives $a_i\ge a_{i+1}$ for i ≥ 1 in range. It suffices to prove $a_0-a_1+a_2-a_3\ge0$, since the rest can be paired starting at i=4. We have q ≥ 4, h₁=q. Clearing positive denominators, the required bound is
$$
F=(q-3)h_2-3h_3-\binom{q-2}{2}\ge 0.
$$

## Adding one pendant edge

Start with t ≥ 1 disjoint four-cycles. Each component contributes four single cells and exactly one legal placement of two cells. A crossing between components would force a four-cycle joining them. The generating polynomial is therefore $(1+4z+z^2)^t$. Substitution at q=4t gives $F=3(t-1)(8t+1)\ge0$.

Adjoin one new leaf and its edge at a vertex of degree d in the current graph. The current number of edges and vertices is q. The d old incident edges form a pairwise conflicting set H. The new edge can be added with any cell of the complementary set L of s=q−d edges. It has no other conflicts because it lies on no four-cycle. The number of two-cell placements increases by s. The number of three-cell placements increases by the number $h_2(L)$ of compatible pairs within L.

Let C be the number of compatible pairs with one member in H and the other in L. Then $h_2=h_2(L)+C$. With q increasing by one, direct subtraction yields
$$
F_{\mathrm{new}}-F_{\mathrm{old}}
=(s-1)(d-2)+C+2\left[\binom{s}{2}-h_2(L)\right].
$$
We have s ≥ 1 since the existing four-cycle has edges away from the attachment vertex. For d ≥ 2 all terms are nonnegative. If d=1, the only edge in H is itself a pendant edge before this step. Suppose it conflicts with h cells of L. They all meet its other endpoint and thus conflict pairwise. Consequently $C=s-h$ and the bracket is at least $\binom h2$. Substitution bounds the increase below by $(h-1)^2$. This proves $F\ge0$ after every attachment. Reversing successive leaf removals constructs every component from its four-cycle with the original chain orders restricted throughout.

Every induced subposet inherits width at most two and the pseudoforest property. The order-ideal convolution for weak order polynomials therefore lifts the linear coefficient bound to every coefficient, by extracting $s t^{j-1}$ from $\Omega_P(s+t)=\sum_I\Omega_I(s)\Omega_{P\setminus I}(t)$ and inducting on size. For a nonempty P, translating $t$ to $t+1$ turns the positive leading term into strictly positive contributions in every degree. The empty poset contributes the constant one.

## Prior work and scope

Brandon Li and Rayan A. Rahmani disproved the unrestricted width-two conjecture. Their 43-element poset has weak linear coefficient $-2098/3179576907$. Li and Rahmani proved the pseudoforest incomparability-graph theorem before this manuscript appeared. [Li and Rahmani, paper and verification code](https://github.com/brandonlign/width-two/tree/d0dce5cb6e2caa4a7475045b9472321db230f641)
