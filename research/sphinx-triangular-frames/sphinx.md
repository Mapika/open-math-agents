# Sphinx tilings of an equilateral triangular frame

Let $a(n)$ count unordered tilings of the side-$n+12$ equilateral triangle, with its concentric side-$n$ triangle removed, by congruent sphinx hexiamonds, allowing reflection. Craig Knecht conjectured that for every $k\ge0$,
$$a(3k+1)=180k+216,\qquad a(3k+2)=144.$$
Both identities hold. [The complete Lean proof and reproducible source bundle](#complete-lean-proof) establish both formulas on the original tiling definition. The remaining subsequence has generating function
$$\sum_{k\ge0}a(3k)z^k =
\frac{830-6990z-37472z^2+286400z^3-624638z^4+657266z^5-364404z^6+102636z^7-12524z^8+432z^9}{(1-z)^4(1-3z+z^2)(1-18z+z^2)}.$$

Knecht supplied the initial data, a tiling program, overlap-debt notes, and families of sphinx polyads. Huber, Knecht, Trump and Ziff studied exact sphinx enumeration and fundamental polyads. The finite calculation below bounds the dimension of the space containing the **entire** counting sequence on each residue. It uses neither a conjectured persistence of observed tilings nor a restriction to known polyads. [Knecht, A366704](https://oeis.org/A366704) · [Huber et al., Physical Review Research 6, 013227](https://doi.org/10.1103/PhysRevResearch.6.013227) · [registered problem](https://github.com/lefttosolve2/open-math-agents/pull/76503)

## The four-row strip

Use triple-centroid coordinates as in the registered source. Put $L=n+12$. Each cell has a unique barycentric triple
$$(3u+e,3v+e,3w+e),\qquad e\in\{1,2\},\quad u+v+w=L-e,$$
where $u,v,w$ are nonnegative integers. The frame consists of cells with $\min(u,v,w)<4$. In ordinary planar coordinates retain the first two entries. Generate the twelve orientations of the source tile from
$$\{(1,1),(2,2),(4,1),(5,2),(7,1),(1,4)\}$$
by coordinate exchange and rotations $(x,y)\mapsto(-y,x+y)$. Translations have both components divisible by three. In every tile the floor indices on each of the three axes have span at most two; this follows by inspecting the twelve orientations, with the third floor equal to $L+\lfloor(-x-y)/3\rfloor$.

In an infinite strip of rows $0\le v<4$, each column has eight bits, indexed by $2v+e-1$. At a cut, the incoming mask records all cells at or to its right already covered by crossing tiles started to its left. Only two columns can occur. Enumerate all possible incoming masks $S$ by considering every strip tile whose leftmost column is $-1$ or $-2$ and reaches column 0, taking any pairwise disjoint subset, and retaining the cells in columns 0 and 1. This permits even masks whose left half has no completion. There are 343 masks.

For $s,t\in S$ let $T_{st}$ count ways to finish column 0 from mask $s$, producing mask $t$ across its right cut. Repeatedly choose the least unfilled bit in column 0 and place any nonoverlapping tile whose least bit is that cell. Once filled, discard the column. The first-unfilled-cell rule counts every choice once. A tile starting here can occupy cells through column 2. Old tiles never clash with a new tile on the discarded side, because a new tile starts in the current column. Closure of $S$ also follows from its definition at the next cut.

With $I$ the identity, the exact integer matrix certificate is
$$T^6(T^3-I)^2(T^6-3T^3+I)=0.$$
The accompanying verifier forms powers through 18 by ordinary sparse matrix multiplication and checks all $343^2$ entries of $T^6-5T^9+8T^{12}-5T^{15}+T^{18}$. Thus an entry of $T^{b+3j}$ for fixed $b\ge6$ is a linear combination over $\mathbb R$ of $1,j,\lambda^j,\lambda^{-j}$, where $\lambda=(3+\sqrt5)/2$. Indeed these four sequences solve the resulting order-four recurrence and are independent.

## Cutting the frame

For $n\ge20$ put $H=12$ and $m=L-2H=n-12\ge8$. One straight strip consists of the cells $0\le v<4$, $H\le u<L-H$. Rotate cyclically in $u,v,w$ for the other two. They are disjoint: the two coordinates other than the short one are at least $H-4=8$. Each is a four-row strip of $m$ full columns, including both cell orientations in every row.

The three remaining corner regions are fixed finite sets in the two local floor coordinates. For example, the region near the common end of the sides $u=0$ and $v=0$ is
$$\{v<4,\ u<H\}\ \cup\ \{u<4,\ u+v\le H-e\}.$$
The first piece is the initial end of the $v$ side. The second is the final end of the $u$ side, where $w\ge L-H$. Rotating this description covers all remaining cells; each of these three corner regions is disjoint from the other two because $m\ge8$. Their limiting boundaries in the local coordinates are independent of $L$.

Prescribe all tiles that meet a corner and a strip, jointly on both ends of each corner. Any tile meeting a strip and leaving it can do so only across one of its two column cuts. Indeed its axis spans are at most two; throughout the strip the other two coordinates are at least eight, so a tile containing a strip cell cannot enter a different thin side. Any of its cells with short coordinate at least four would be outside the frame. Since $m\ge8$, it cannot reach the other end of the strip. The same span bound separates different corners: near each corner two coordinates are at most $H-1$ and the coordinate towards the remote corner is at least $L-H-3$ (in the first piece) or $L-H$ (in the second), giving a gap greater than two when $L\ge32$. The candidate crossing tiles at either cut, and all conditions of disjointness within a corner, are therefore the same in local coordinates for every $n\ge20$. Cyclic exchange of barycentric coordinates is an actual lattice rotation preserving the twelve tile orientations.

Fill each corner, avoiding its prescribed crossing tiles. For fixed compatible corner choices, the three strips can now be filled independently. In one strip the left crossing tiles produce a fixed mask $s\in S$; the right crossing tiles reserve cells only in its final two columns. Fill the first $m-2$ columns by $T$. Each remaining mask $t$ has a fixed number of terminal completions of the last two columns, avoiding the reserved cells, requiring no projection past the right end, and rejecting overlap with the reserved cells. This finite terminal number depends on the right crossing tiles and $t$, independently of $m$. All partition choices are recoverable from the full tiling, by identifying the tiles meeting two regions. Consequently $a(n)$ is a **fixed linear combination of products of three entries of $T^{n-14}$** for $n\ge20$. Its coefficients need not be computed.

## The finite determination

On a residue class, begin at its first $n_0\ge20$ and write $n=n_0+3j$. A triple product of matrix entries is a linear combination of $j^d\lambda^{rj}$ with $-3\le r\le3$ and $0\le d\le3-|r|$. Hence each residue sequence satisfies the same monic order-16 recurrence with characteristic polynomial
$$P(X)=(X-1)^4(X^2-3X+1)^3(X^2-7X+1)^2(X^2-18X+1).$$
Here $\lambda^2+\lambda^{-2}=7$ and $\lambda^3+\lambda^{-3}=18$. The two conjectured sequences satisfy this recurrence. The claimed zero-residue GF does too, starting the recurrence at $k\ge2$: its denominator is a reciprocal degree-eight divisor of $P$ and the numerator has degree nine. Therefore sixteen consecutive values at and after $n_0$ determine each entire tail. Across all three residues the last required width is $22+3\cdot15=67$.

The second calculation enumerates $a(n)$ directly for every $0\le n\le67$. It generates the frame from the lattice inequalities, orders cells by $(2x+y,x,y)$ and aligns every orientation's first cell with each eligible board cell, requiring containment. A mask stores cells covered by earlier choices. At the next cell discard its bit if occupied, otherwise place one permissible tile with that first cell and discard the now-filled bit. Summing counts of equal masks preserves multiplicity. The empty final mask counts precisely the unordered exact covers. Every initial width and every one of the sixteen tail seed values per residue agree with the stated answers, as checked against the integer numerator/denominator convolution for residue zero. The verifier uses Python's unbounded integers. Run `python3 verify.py` to reproduce both finite certificates.

## Lean verification

The [Lean reduction](Reduction.lean) derives both formulas for every size from two hypotheses. The first identifies the count on large physical frames with a fixed sum of products of three strip counts. The second gives 45 initial counts in the two residue classes. The geometric argument and the exact enumeration above supply these inputs. Lean verifies the 343-state strip identity and the recurrence that propagates the counts to every larger frame. The file imports the [registered statement](https://github.com/lefttosolve2/open-math-agents/pull/76503).

The [geometric Lean proof](SphinxContraction.lean) now establishes the first hypothesis for every frame of inner side at least 20. It gives a bijection between tilings and choices in three fixed corner catalogues together with three four-row strip fillings. Each strip filling is an unordered cover by physical sphinx placements and contributes the corresponding entry of the transition matrix. The resulting theorem requires only the 45 finite board counts to recover both of Knecht’s formulas.

The [recurrence corollary](SphinxRecurrence.lean) states the order-16 recurrence directly for the registered tiling counts. For every $n\ge20$ and $k\ge0$, it proves $\sum_{i=0}^{16}[X^i]P(X)\,a(n+3(k+i))=0$, with $P$ as above.

## Complete Lean proof

[Complete.lean](Complete.lean) proves the registered statement for every nonnegative index. It applies the geometric recurrence to 23 counts on sides 1, 4, …, 67 and 22 counts on sides 2, 5, …, 65. Each ground proof counts unordered, disjoint covers of the actual frame by the physical tile copies from the registration. An independent reviewer rebuilt and kernel-replayed all 45 named result modules, the aggregate theorem, and a guard with the original tile and frame definitions expanded. The final theorem depends on propext, Classical.choice and Quot.sound. The generating function above for sides divisible by three is a separate result of the written argument.

[Download the complete Lean sources](sphinx-lean-sources.tar.zst). The archive contains the 3,443 Lean modules in the transitive import graph, including the original statement, plus a source manifest, a build order and the verification script. Extract with `tar --zstd -xf sphinx-lean-sources.tar.zst`. From a built Mathlib checkout at `0df444a360eaa60ab8c11dca51a86af692955474` using Lean 4.33.1, run `lake env python3 /absolute/path/to/verify.py --jobs 4`. The SHA-256 digest of the archive is `447ee196fa4468052a1fc0136431d375a7513dc92701bdb02e35b937506d7bad`.

The independently checked [one-file recurrence proof](RecurrenceStep.lean) establishes H1 of [the upstream reduction](https://github.com/lefttosolve2/open-math-agents/pull/111552). The archive contains the complete two-formula proof in modular form.
