# The distinct-polyomino area bound fails for square dissections

Write $U(n)$ for the maximum number of distinct free polyominoes of total area $n^2$ and $D(n)$ for the maximum number in a dissection of the $n$-by-$n$ square. Shapes are nonempty, edge-connected sets of unit grid cells. Translations, rotations and reflections preserve their type. Ken Duisenberg asked the dissection problem for $n\le8$ in 2008. In 2019 Charlie Neder conjectured $D(n)=U(n)$ for every $n$. [Duisenberg's puzzle](https://ken.duisenberg.com/potw/archive/arch08/080912sol.html) · [Neder's conjecture, A144876](https://oeis.org/A144876)

Shiva Pochampally submitted an [earlier independent Lean disproof](https://github.com/lefttosolve2/open-math-agents/pull/72234) on 29 November 2026. It uses shapes with two isolated holes and an area exchange. Here we give an explicit small witness and prove that the gap tends to infinity.

**Theorem.** At side $65$, $U(65)=557$ and $D(65)\le556$. More generally, $U(n)-D(n)\to\infty$ as $n\to\infty$.

A cell absent from a tile but surrounded on all four sides by that tile must be a monomino in any square dissection containing it. Indeed, the hole lies in the board because the board contains its neighbors and is a rectangle. Its piece has no neighboring cell through which a path could leave it. Thus distinct tiles in a dissection can enclose at most one such cell altogether. The forced cells of two disjoint tiles cannot coincide because the four surrounding cells would then belong to both tiles.

**Side 65.** The free polyomino counts at sizes $1$ through $8$ are $1,1,2,5,12,35,108,369$. There are $1285$ at size $9$. These classical counts can also be reproduced by successively adjoining an edge-neighbor and retaining one representative up to the eight square symmetries and translation. Removing a leaf of a spanning tree of the cell adjacency graph proves that this generation misses no type. [Redelmeier's enumeration](https://barequet.cs.technion.ac.il/poly-papers/math-cs/1981-Redelmeier.pdf) · [Free polyominoes, A000105](https://oeis.org/A000105)

All $533$ types of size at most $8$ have total area $4007$. Taking all of them, $23$ distinct shapes of size $9$, and one bar of size $11$ gives $557$ types and area $4225=65^2$. Conversely, for any unrestricted collection of $k$ types and this total area,
$$
9k-4225=\sum_P(9-|P|)\le 9\cdot533-4007=790,
$$
so $k\le557$.

Four of the counted types force monominoes. Start with the $3$-by-$3$ square on coordinates $0,1,2$ in each direction, and remove its center and the corner $(0,0)$. This seven-cell path is the first type. The second is the full eight-cell frame around the center. For the third and fourth, append to the seven-cell path either $(1,-1)$ or $(2,-1)$. The former extends an endpoint of the path, while the latter creates a vertex of degree three. The full frame has a different bounding box from either extension. The four types are pairwise noncongruent and each surrounds the center on all four sides. At most one can appear in a dissection. At least three positive contributions of size at least one are therefore lost in the preceding bound, giving $9k-4225\le787$ and $k\le556$.

**The growing gap.** For $j\ge0$ let $F_j$ be the $5$-by-$3$ rectangle with the cells $(1,1)$ and $(3,1)$ removed, with a horizontal tail of $j$ cells attached at a corner, extending outside the rectangle. Each $F_j$ is connected, has area $13+j$, and surrounds two distinct missing cells. No $F_j$ can occur in any dissection into distinct types, since it alone would force two monominoes.

Fix a desired gain $r\ge1$. Take $r+1$ of these forbidden types and let $S$ be their total area. In any dissection let $X$ be the largest tile area. For all sufficiently large $n$ we have $X>2S$ in every dissection. Indeed there are only finitely many free types of size at most $2S$, so collecting them all has bounded total area. Finiteness follows by translating one cell to the origin: each of the other cells is reached in fewer than $2S$ steps along a spanning tree, so all translated shapes lie in one finite box.

Suppose there is a second tile of area $Y>S$. In the unrestricted collection remove the tiles of areas $X,Y$ (possibly equal areas but different tiles). Insert the $r+1$ forbidden types and a bar of area $X+Y-S$. This bar is larger than $X$, the inserted types are absent from the dissection, and all new areas are positive. The total area is unchanged and the cardinality increases by $r$. If all tiles other than the chosen largest have areas at most $S$, remove only that largest tile and insert the same $r+1$ types and a bar of area $X-S>S$. The cardinality increases by $r+1$. The argument applies in particular to a dissection of maximum cardinality. This proves the limit and the disproof independently of the small polyomino counts.
