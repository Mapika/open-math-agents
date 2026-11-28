# A sharp 43-element threshold for two cross-chain relations

**Theorem.** Start with two finite disjoint chains and add at most two relations between the chains, in either direction, taking the transitive closure. Among the resulting posets, the smallest number of elements for which the weak order polynomial has a negative coefficient is **43**. The same minimum holds if the specified coefficient is the linear one.

Li and Rahmani supply the upper bound. On chains of lengths 22 and 21 they add $A_1<B_{17}$ and $A_{13}<B_{18}$ and obtain linear coefficient $-2098/3179576907$. Their paper also proves a 61-element minimum in a more restricted family. The lower bound here allows both generating relations to have arbitrary endpoints and orientations. It leaves open the minimum among posets with more cross-chain generators. [Li and Rahmani, paper and verification code](https://github.com/brandonlign/width-two/tree/d0dce5cb6e2caa4a7475045b9472321db230f641)

## Counting the linear coefficient

Write $a,b$ for the chain lengths, with $1\le a\le b$, and $N=a+b$. The case of a single chain follows from its binomial order polynomial. Mark cell $(i,j)$ when $A_i$ and $B_j$ are incomparable. Write $h_k$ for the number of ways to choose $k$ marked cells strictly increasing in both coordinates. The width-two rook correspondence and the order-polynomial expansion give
$$
 N[t]\Omega_P(t)=\sum_{k=0}^{a} \frac{(-1)^k h_k}{\binom{N-1}{k}}.
$$
These formulas are also used in Li and Rahmani's paper. To see the correspondence directly, label by the linear extension that chooses an available $A$ before an available $B$. Each incomparable $A_i$ then precedes $B_j$ in this labeling. In any other linear extension the descents are precisely adjacent pairs $B_j,A_i$ with incomparable endpoints; they have strictly increasing indices along each chain. Conversely, an increasing selection determines a unique extension. For each selected $(i,j)$ in order, fill the initial segments up to $(i-1,j-1)$ in increasing label order and append $B_j,A_i$. Fill the last segment in increasing label order as well. Both $(i-1,j-1)$ and $(i,j)$ are order ideals by incomparability. At the join before $B_j$, preceding labels from either chain are smaller than its label; at the join after $A_i$, subsequent labels are larger. Thus the selected descents are exactly the descents produced. An extension with $k$ descents contributes $\binom{t+N-1-k}{N}$ to $\Omega_P(t)$, by sorting a weak map with ties in increasing label order. Its linear coefficient is $(-1)^k/(N\binom{N-1}{k})$.

## All boards through size 42

A relation $A_r<B_s$ deletes cells $i\le r,\ j\ge s$. A relation $B_q<A_p$ deletes cells $i\ge p,\ j\le q$. These deletions describe all comparabilities between chains: any path witnessing a cross-chain comparison can be shortened to use just one cross edge, since any subpath leaving and returning to one chain has its endpoints already ordered there.

Exchange chain names to enforce $a\le b$. Under order duality the weak order polynomial is unchanged, so a lone generator and a pair of generators with the same orientation can be taken in the $A$-to-$B$ direction. Two such generators with nested deleted rectangles reduce to one; otherwise their endpoints can be indexed $r<p$ and $s<q$. For opposite orientations every parameter choice is included except $r\ge p$ and $q\ge s$, which would create a directed cycle. These tests and the case of zero generators cover every possible board in the theorem.

The [exhaustive integer checker](https://github.com/Mapika/open-math-agents/blob/research/width-two-cover-relations/research/width-two/width_two_two_relations.cpp) counts rook placements row by row. When adding row $i$, a placement of size $k$ ending in its marked cell $(i,j)$ comes from a placement of size $k-1$ in the old rows and columns strictly before $j$. Summing these increments from left to right gives the cumulative count for each prefix of columns. Multiplying the displayed linear coefficient formula by the least common multiple of its positive denominators gives an integer whose sign is tested directly. For $N\le43$ the rook counts are bounded by $2^{43}$, and the common denominator divides $\mathrm{lcm}(1,\dots,43)$: the identity $\mathrm{lcm}_{0\le j<N}{N-1\choose j}=\mathrm{lcm}(1,\dots,N)/N$ also gives this bound. The checker uses unsigned 64-bit counts and denominators and signed 128-bit sums. Even the sum of absolute values is below $2^{113}$.

Running the checker for sizes 2 through 42 tests **15,705,977 parameter choices** with zero negative linear coefficients. These include isomorphic presentations. For example it checks 2,147,628 choices of total size 42 alone. To reproduce, compile the supplied C++17 file with GCC or Clang using optimization and run the resulting program with arguments `2 42`.

## From the linear term to all degrees

The class is closed under taking induced subposets. Restrict the two chains and intersect each of the at most two deleted rectangles with the surviving indices. A nonempty intersection is again the rectangle of one cross relation between the retained chains. A single remaining chain is allowed. For a nonempty poset in the class with at most 42 elements, use the order-ideal convolution
$$
 \Omega_P(x+y)=\sum_{I\text{ ideal of }P}\Omega_I(x)\Omega_{P\setminus I}(y).
$$
For $k\ge2$ take the coefficient of $x y^{k-1}$. On the left it is $k[t^k]\Omega_P(t)$. Only nonempty proper ideals contribute on the right, where all factors have nonnegative coefficients by induction on size. Together with the checked linear term and the zero constant term for a nonempty poset, this proves coefficient nonnegativity in every degree through size 42. Li and Rahmani's example at 43 attains the threshold. [Order-ideal induction in Ferroni, Morales and Panova](https://doi.org/10.1112/plms.70204)

## Independent internal review

The reviewer re-enumerated all 15,705,977 presentations by counting legal binary shuffles by last chain and number of descents. That implementation constructs the natural labeling explicitly. This guards against assigning a spurious descent when a generator runs from the second chain to the first. Its counts agree at every size through 42, and its exact calculation on Li and Rahmani’s witness returns the negative fraction above.
