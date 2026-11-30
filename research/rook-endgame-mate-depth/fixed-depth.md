# Fixed mate distance for king and rook against king

Let $A(n,k)$ be the number of positions, up to the eight symmetries of the square, in king and rook against king on an $n$ by $n$ board at distance exactly $k$ plies from checkmate under optimal play. The side to move is part of the position. We use the tablebase convention of the source. Legal positions may have no predecessor, a capture of the rook is a draw, and checkmate takes priority at a terminal position. [OEIS A358339](https://oeis.org/A358339)

**Theorem.** For every fixed $k\ge0$ there are rational polynomials $P_k,Q_k$ such that, for all sufficiently large $n$,
$$
 A(n,k)=P_k(n)+\mathbf1_{n\ \mathrm{odd}}Q_k(n),
 \qquad \deg P_k\le3,\qquad \deg Q_k\le1.
$$
The odd-board correction $Q_k(n)$ is nonnegative for large odd $n$. In particular, the cubic and quadratic coefficients agree across parities. The proof gives a finite procedure to find the eventual polynomials at any specified depth.

The source already gives formulas at small depths. In particular its formulas for $k=4$ and $k=5$ include parity-dependent linear terms, with the latter credited as corrected by Alper Ferudun. These cases are consistent with the affine bound and preclude a general parity-independent formula. The source also describes eventual quadratic behavior at higher depths, which the cubic bound leaves open. [Source formulas](https://oeis.org/A358339/internal)

Brumleve, Hamkins and Schlicht proved that bounded-horizon chess with a fixed collection of pieces can be expressed in Presburger arithmetic. Woods' counting theorem then suggests quasipolynomial behavior. To control the period and the degree of its parity correction we use a smaller class of formulas available for rook and kings. [Brumleve, Hamkins and Schlicht](https://arxiv.org/abs/1201.5597) · [Woods](https://arxiv.org/abs/1211.0020)

### The fixed-horizon game

Write each coordinate in $[0,n-1]$. In each axis allow comparisons $u-v\le c$ for fixed integer $c$, where $u,v$ are piece coordinates on that axis or its two board endpoints. Allow Boolean combinations, including combinations of comparisons from different axes. Equality of squares is a pair of equalities. King steps and attacks use coordinate differences of absolute value at most one. Rook steps and attacks require an equal file or rank, and blocking is expressed by a piece coordinate lying strictly between the two endpoints on that line. These rules, absence of overlaps, nonadjacency of kings, and the condition that the player who just moved did not leave their king in check describe legal tablebase states and legal moves. Use a finite case distinction for the side to move and the presence of the rook.

For a fixed horizon $j$, the set of positions where White can force mate in at most $j$ plies has a formula in this language with quantified successor coordinates. At depth zero require checkmate. At the next depth include checkmate and use an existential legal successor on White's turn, or a nonempty legal successor set all of whose members win within the preceding depth on Black's turn. Nonemptiness excludes stalemate. Subtract the preceding winning set to obtain distance exactly $k$, using just the depth-zero set when $k=0$. Every quantified integer coordinate can be eliminated: put its Boolean formula in disjunctive normal form, replacing a negated integer inequality by the reversed one with constant adjusted by one. In each conjunction containing the variable $z$, compare every lower bound $u+a\le z$ with every upper bound $z\le v+b$. Their pairwise comparisons are sufficient for an integer $z$ to exist; missing bounds impose no condition. Universal quantifiers are handled by negation. The result is a Boolean combination of comparisons of the same kind. In particular no comparison links an $x$ coordinate with a $y$ coordinate. Here and below this restriction is on the atomic comparisons; arbitrary Boolean dependencies between the axes are allowed.

### Counting orbits

First count labeled positions. On each axis order the three coordinates and the two labeled board endpoints, allowing ties. Given this weak order, the distinct values have positive successive gaps summing to $n-1$. Choose $T$ at least the largest absolute constant in the eliminated formula. Record each gap up to $T$ exactly and mark each remaining gap as long. Every atomic comparison is determined by these records because a positive sum containing a long gap exceeds $T$. For a fixed record with short-gap sum $s$ and $r>0$ long gaps, the number of assignments, for sufficiently large $n$, is
$$
 \binom{n-1-s-r(T+1)+r-1}{r-1}.
$$
If there are no long gaps the record is absent for all large $n$. The two axes can be counted separately for each pair of records, summing only over pairs accepted by the formula. Hence the labeled count is eventually a polynomial.

Apply Burnside's lemma with pieces distinguished by role and color. A nonidentity rotation fixes at most one board square and cannot fix a three-piece position. Each of the two diagonal reflections has the same fixed-position count, as they are conjugate. On the main diagonal each piece has $x=y$; substituting into the eliminated formula leaves a single coordinate list with ordinary difference comparisons. The same gap argument yields an eventual polynomial.

Horizontal and vertical reflections are also conjugate. Their fixed-position counts vanish on even boards. On an odd board of side $n$ write $n=2m+1$ and consider vertical reflection. Every piece must have $x=m$. Comparisons on this axis now concern only $0,m,2m$ and have constant truth values for sufficiently large $m$. The other axis has the ordinary one-dimensional gap count above, measured in $n$. Thus on odd boards the fixed-position count is eventually a polynomial in $n$. Dividing the identity and diagonal contributions by eight gives $P_k$; twice the count for one axial reflection divided by eight gives $Q_k$.

### Degree

At mate the rook checks along a rank or file. Suppose it checks along a rank. The adjacent squares immediately above and below the black king, when on the board, are not attacked by the rook and cannot contain either other piece. If both are present, the white king could attack both only from a square in the black king's rank at horizontal distance at most one, contrary to king nonadjacency. Hence the black king is on the boundary. At least one of these squares is present and must be attacked by the white king. The kings are therefore within Chebyshev distance two. The file case follows by rotation.

Every position at finite distance $k$ has at least one legal line reaching mate within $k$ plies. Along the line the black king moves at most $k$ steps, and the two kings together move at most $k$ steps. The black king therefore starts within $k$ of the boundary, and the two kings start within distance $k+2$ of each other. There are $O_k(n)$ choices for the black king, $O_k(1)$ remaining choices for the white king, and at most $n^2$ for the rook. The labeled count and the two diagonal counts are each $O_k(n^3)$, which gives the asserted degree of $P_k$.

In a position fixed by vertical reflection on a sufficiently large odd board the black king is on the middle file. Its distance to either vertical edge exceeds $k$, so it must be within $k$ of the top or bottom edge. There are $O_k(1)$ choices for that king, $O_k(1)$ for the white king and at most $n$ for the rook. This gives the affine bound for $Q_k$. The constants and the threshold may depend on $k$; the argument does not settle the source's strict monotonicity conjecture as both parameters vary.
