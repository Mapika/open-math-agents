# How large must weights preserving maximum independent sets be?

For a finite simple graph $G$ with positive integer vertex weights $w$, write
$\mathcal I(G,w)$ for its family of maximum-weight independent sets. Let
$B(n)$ be the least integer such that every such instance on $n$ vertices has
positive integer weights $w'$ with the same family and maximum entry at most
$B(n)$. Bart Jansen asked whether $B(n)=2^{o(n)}$, and whether the general
upper bound could be improved for graphs. [Original question, March 2020](https://mathoverflow.net/questions/354319)

**Theorem.** $\log_2 B(n)=\Theta(n\log n)$. More precisely, as $n$ grows,

$$
\tfrac14 n\log_2 n-O(n)\ \le\ \log_2 B(n)\ \le\ \tfrac12 n\log_2 n.
$$

## Lower bound

Let $A$ be an invertible $m$-by-$m$ zero-one matrix and choose indices
$i,j$. Write $t=A^{-1}e_j$. We build a graph on at most $2m+1$ vertices
for which every equivalent positive integer weighting has an entry at least
$|t_i|$. We may assume $t_i\ne0$.

Introduce one data vertex for each nonzero entry of the column vector $u$
obtained by appending $-1$ to $t$. The last entry has its own vertex $z$.
Join two data vertices exactly when their entries have opposite signs.
Choose an integer $D>0$ clearing the denominators of $t$. Give each data
vertex its absolute entry times $D$. Let $M$ exceed the sum of all data
weights by one.

Introduce a clique of $m$ further vertices $s_1,\ldots,s_m$. In row $r$
of the zero-one matrix $[A\mid e_j]$, let $P_r$ and $N_r$ be the sets
of data vertices selected by a one in this row, of positive and negative sign
respectively. Join $s_r$ to every data vertex outside $P_r\cup N_r$, and to no
data vertices inside that union. Since $[A\mid e_j]u=0$, the weights of $P_r$
and $N_r$ have a common sum $h_r$. Set $w(s_r)=M-h_r>0$.

An independent set without a clique vertex weighs less than $M$. Any other
independent set contains just one $s_r$ and uses data from only one of
$P_r,N_r$, so weighs at most $M$. Both $\{s_r\}\cup P_r$ and
$\{s_r\}\cup N_r$ have weight exactly $M$. Empty rows after the deletion
of zero coordinates impose the identity $0=0$ and cause no exception.

Suppose $w'$ preserves the optimum family. For each $r$, canceling the
common weight $w'(s_r)$ in the two displayed optima gives equal side sums
under $w'$. Define $x_\ell$ to be $w'(\ell)$ with the sign of $t_\ell$
if $t_\ell\ne0$, and zero otherwise. The $m$ equalities read
$Ax=e_j w'(z)$. Thus $x=t\,w'(z)$, and
$w'(i)=|t_i|\,w'(z)\ge |t_i|$.

The Main Theorem of Alon and Vũ gives, for each sufficiently large $m$,
an invertible zero-one matrix with an inverse entry of absolute value at
least $2^{\frac12m\log_2 m-O(m)}$. Choose
$m=\lfloor(n-1)/2\rfloor$, build the graph above, and add isolated vertices
of weight one to obtain exactly $n$ vertices. All isolated vertices belong
to every optimum for every positive weighting, so restricting an equivalent
weighting to the original graph preserves its optimum family. Substitution of
this $m$ proves the lower bound. [Alon and Vũ, 1997, Main Theorem, §2](https://web.math.princeton.edu/~nalon/PDFS/av1.pdf)

## Upper bound

Choose one optimum $S_0$ for $w$. In real variables $y_v$ impose
$y_v\ge1$ for every vertex, $y(S_0)-y(S)=0$ for all other optima $S$,
and $y(S_0)-y(T)\ge1$ for all independent nonoptima $T$.
Here $y(U)$ denotes the sum on $U$. The integer vector $w$ is feasible.
To find a vertex of this polyhedron, minimize $\sum_v y_v$.
The sublevel set cut out by $\sum_v y_v\le\sum_v w_v$ is nonempty and compact,
so the minimum is attained. The face of minimizers is compact and has an
extreme point. That point is also extreme in the original polyhedron.

At a vertex select $n$ independent tight rows and denote their coefficient
matrix by $C$. Entries of $C$ and its right hand side have absolute value
at most one. Multiplying $y$ by $|\det C|\ge1$ gives positive integer
weights by Cramer's rule. These preserve all ties and strict inequalities.
Each coordinate is the absolute value of a determinant of an $n$-by-$n$
matrix with entries of absolute value at most one. Hadamard's inequality
bounds it by $n^{n/2}$.

## The earlier exponential obstruction

The negative answer to the subexponential question also follows from the
facet-product theorem for stable set polytopes due to Chvátal and Cunningham.
The five-cycle has the facet $\sum_v x_v/2\le1$. The five independent pairs
give five linearly independent incidence vectors, since their incidence
matrix is that of an odd cycle. Replacing a vertex of coefficient $a$ by
a five-cycle leaves the old coefficients at the other vertices and assigns
$a/2$ to each new vertex by the facet-product theorem. Starting from a
five-cycle, always replace a vertex of least coefficient. After $k-1$
substitutions the graph has $4k+1$ vertices and a positive facet normal
with maximum-to-minimum ratio $2^{k-1}$. The stable set polytope is full
dimensional because it contains zero and all unit vectors. Its maximizing
incidence vectors span the facet affinely, so every weighting with the same
optimum family is proportional to the facet normal. Clearing denominators
gives positive integer instances witnessing $B(4k+1)\ge2^{k-1}$.
[Facet-product formula, Theorem 15 and references 6 and 8](https://optimization-online.org/wp-content/uploads/2005/12/1256.pdf)

Jansen, Roy and Włodarczyk proved the linear bound for preserving optimal
vertex covers of bipartite graphs. Their exponential lower bound on bipartite
graphs compares all inclusion-minimal covers. The graph family above may
contain triangles, and its proof uses only ties between optimal sets.
[On the Hardness of Compressing Weights, 2021](https://arxiv.org/abs/2107.02554)

## Independent internal review, 28 November 2026

The reviewer checked the graph construction against the original question. The
strongest objection was that deleting zero coordinates might erase a row tie
and allow an equivalent weighting to change the forced ratio. Reinstating the
deleted coordinates as zero in $x$ gives the identity in every row, including
an empty selected row. Invertibility then forces $x=t\,w'(z)$ for every
equivalent weighting. The proof requires positive weights. If zero input weights
are allowed while the replacement must be positive, even an isolated vertex of
weight zero has no equivalent replacement.

An independent enumeration tested every invertible zero-one matrix and every
inverse column in orders one through three, covering 535 graph instances. It
also tested all columns of the nonsingular matrices in 200 sampled matrices
of each of orders four and five, adding 648 instances. Exhaustive enumeration
of vertex subsets in each graph recovered exactly the displayed optimum sets.
This finite check concerns the graph construction. The every-order lower bound
comes from the Alon–Vũ Main Theorem, including its arbitrary-order argument in
§2.4. The reviewer also checked the positive feasible point, existence of an
extreme point, and determinant scaling in the upper bound. The review accepts
the order $n\log n$ for the logarithm. Its optimal leading constant remains
undetermined by these bounds. This is a paper proof, without a Lean certificate.

## Direct exponential witness checked in Lean

There are two data vertices of weight $2^i$ at each level $0\le i\le k$.
Data vertices are adjacent exactly when their levels differ. For each level
$i<k$ and each of the two vertices $v$ at level $i+1$, add a selector $s$.
Make the selectors a clique. Join $s$ to all data vertices except $v$ and
the two vertices at level $i$. Give it weight $M-2^{i+1}$, where $M$ is
one more than the sum of all data weights. The set consisting of $s$ and
$v$ ties the set consisting of $s$ and the two level-$i$ vertices, each
attaining the global maximum $M$. Under equivalent weights, each level-$i+1$
weight therefore equals the sum of the two level-$i$ weights. Induction
from positive weights at level zero forces both top weights to be at least
$2^k$ on a graph with $4k+2$ vertices. The Lean theorem verifies this
construction and the resulting refutation of a uniform subexponential bound.
The stronger quantitative lower bound above uses Alon and Vũ's matrix theorem.
[Lean proof](JansenWeightCompression.lean)
