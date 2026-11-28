# Local Hamiltonian reroutings in a cycle plus triangles

Consider a simple graph whose edges are the disjoint union of a Hamilton cycle $C$ and a spanning collection of $m$ disjoint triangles. Call a nonempty proper interval of consecutive vertices on $C$ **matchable** if the triangle edges in that interval contain a perfect matching of its vertices.

**Theorem.** Every such graph with two, three, or four triangles has a matchable interval. For every $m\ge5$ there is such a graph with none. The number of matchable intervals in any particular graph can be read off exactly from one walk in a binary cube. If the graph has $k$ vertex-disjoint matchable intervals, it has at least $2^k$ distinct Hamilton cycles that retain every edge of $C$ between those intervals and their complements.

The existence of a second Hamilton cycle for this entire graph class already follows by applying Thomassen's independent dominating set theorem to a color class of a Fleischner–Stiebitz three-coloring. Our question concerns whether one can find it by rerouting a single interval using a perfect matching of triangle edges. The parity argument giving the rerouting is Smith's theorem for cubic graphs, in Thomason's path-rotation formulation. Sheehan's conjecture concerns all 4-regular Hamiltonian graphs. [Thomassen on cycle-plus-triangles coloring and the parity method](https://backend.orbit.dtu.dk/ws/portalfiles/portal/138545849/1_s2.0_S0095895617300965_main.pdf) · [Thomason on Hamiltonian cycles](https://www.dpmms.cam.ac.uk/~agt2/HC.pdf)

## Counting the intervals

Label the triangles $0,\ldots,m-1$ and write down the labels of the vertices in cyclic order. Each label occurs three times. No two cyclically consecutive letters agree, since the graph is simple and the two edge sets are disjoint. Conversely every such word describes a graph of this kind.

Cut the cyclic word at any boundary. At each of its $3m$ boundaries, take the vector of parities of the letters seen since the cut, using the initial boundary once. Identify a vector $v$ with its bitwise complement $v+\mathbf 1$. If $f_q$ is the number of visited boundaries in the resulting class $q$, the number of matchable intervals is exactly
$$\sum_q \binom{f_q}{2}.$$
Indeed, an interval has a perfect triangle-edge matching exactly when it uses zero or two vertices of each triangle. These two vertices, when present, have a unique edge between them. Two different boundaries determine two nonempty intervals around the circle. Their parity vectors are complementary, since every label occurs three times in the full word. Exactly one is all even when their boundary classes agree, and neither is all even when their classes differ.

There are $2^{m-1}$ classes. For $m=2,3,4$ the $3m$ boundaries exceed this number. Distributing them as evenly as possible bounds the sum below by $6,6,4$, respectively. These bounds are exact: the cyclic words `010101`, `010120212`, and `010102321323`, respectively, give equality by the displayed formula. A simple graph of this form requires $m\ge2$.

## First obstruction and extension to every larger size

For five triangles take the cyclic word
$$0,1,0,2,1,3,1,2,4,3,2,0,4,3,4.$$
With label $i$ represented by bit $2^i$, encode a class by the smaller of the two complementary integers. The successive boundary classes are
$$0,1,3,2,6,4,12,14,10,5,13,9,8,7,15.$$
They are pairwise distinct, so the word has no matchable interval. Its cyclic neighbors are distinct, hence it defines a simple 4-regular graph on 15 vertices.

Insert one new letter in each of three distinct gaps, using the same new label in all three. The cyclic word still defines a simple graph. An all-even interval in the new word would project, upon deleting its new letters, to a cyclic segment of the old word with all counts even. It cannot project to the full old word, whose counts are odd, or to a nonempty proper segment by the induction hypothesis. An interval consisting only of new letters contains just one, because their gaps were distinct. This proves the obstruction for every larger $m$.

## Turning an interval into a second path

Let $s,t$ be the ends of a matchable interval. Its length in vertices is at least four, since adjacent vertices belong to different triangles. Keep its red path, its blue perfect matching, and a distinguished new closing edge $st$. The graph on the interval is cubic, and only the closing edge can be parallel to another edge. The number of Hamilton cycles containing the closing edge is even. Here is the path-rotation argument for this precise parallel-edge boundary case.

Take as vertices of an auxiliary graph the Hamilton paths beginning with the oriented closing edge $s,t$. For a path ending at $w$, rotate its tail around any neighbor of $w$ other than its predecessor or $s$. This is reversible, preserves the initial edge, and distinct choices have distinct new ends. The terminal vertex is neither $s$ nor $t$, so it has three distinct neighbors. The degree of this path in the auxiliary graph is $2-\mathbf 1_{ws\text{ is an edge}}$. Its odd-degree vertices are in bijection with the Hamilton cycles through the distinguished edge, using the specified orientation. The handshaking lemma proves the parity. The original red interval gives one such cycle, so there is a different one. Deleting the distinguished edge yields a second spanning $s$–$t$ path on the interval.

For disjoint intervals choose the red path or a second one independently, keeping the edges of $C$ between successive pieces. Each choice produces a Hamilton cycle. A change on one interval introduces a blue edge there, so the $2^k$ edge sets are distinct. The five-triangle obstruction rules out only a perfect matching on a cyclic interval. It still has another Hamilton cycle by the earlier theorem.

[Reproducible checks](sheehan_triangle_intervals.py)
