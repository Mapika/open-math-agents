# Small outdegree and bounded arc length in the integer-line digraph problem

Assume throughout that the digraph is loopless, has no digons, has finite outdegrees, and satisfies
`|T(v)| = |N(v)|` for every vertex. Here `N(v)` denotes the outneighbors of v and
`T(v) = (⋃_{u∈N(v)} N(u)) ∖ N(v)` is the strict second outneighborhood.

**Proposition 1.** Every infinite strongly connected digraph satisfying these assumptions has minimum outdegree at least three.

**Proof.** Strong connectivity excludes sinks. If a vertex has a unique outneighbor u, then its strict second neighborhood equals N(u), so u also has outdegree one. This propagates to every vertex reachable from the first one. A strongly connected graph of outdegree one is a single finite directed cycle, since its initial vertex must be reached again by its forward orbit.

Suppose a vertex v has outdegree two, with N(v) = {a,b}. All outdegrees are at least two by the first paragraph. If a and b are nonadjacent, N(a) and N(b) are subsets of T(v). They both equal this two-element set. Otherwise interchange their names if needed to assume a → b. Since b cannot point to a or itself, N(b) = T(v). Also N(a) ⊆ {b} ∪ N(b). If a has three outneighbors, then N(a) = {b} ∪ N(b), so every strict second neighbor of a belongs to T(b). Indeed a path a → b → z ends in N(a), and a path a → y → z through y ∈ N(b) either ends in N(a) or contributes to T(b). This gives |T(a)| ≤ 2, contradicting |N(a)| = 3. Both successors of v consequently have outdegree two in either case. Strong connectivity propagates outdegree two throughout.

If some vertex v has a pair of adjacent successors, write N(v) = {a,b} with a → b. The preceding argument shows that N(a) = {b,c} with c ∈ N(b). Thus b → c, so a also has a pair of adjacent successors. Whenever the successors are adjacent, let f select the one pointing to the other. Then f(v) = a and f(a) = b. Iteration shows that every f-iterate x of v has N(x) = {f(x), f²(x)}. Every vertex reachable from v lies on this forward orbit. A return from a to v forces a positive period, making the orbit finite.

In the remaining case all pairs of successors are nonadjacent. For a fixed v, the vertices reachable in exactly one step form a pair P₁. Its two vertices have identical two-element outneighborhoods, forming P₂. Iteration gives a pair Pᵢ at each positive time, whose vertices share Pᵢ₊₁ as their outneighborhood. A return to v at time k ≥ 1 gives Pₖ₊₁ = N(v) = P₁, and hence the sequence repeats. Strong connectivity now puts every vertex in a finite union of pairs. ∎

**Proposition 2.** An integer-line example, with arbitrary dependence of the arcs on the vertex, would have to contain an arc of absolute length at least four.

**Proof.** Suppose every arc has length at most three. For an interval I of l ≥ 4 vertices, let M(I) count internal unordered pairs at distances one through three having no arc. The interval contains 3l−6 such possible pairs, and exactly 12 additional possible pairs cross its boundary. Therefore
`M(I) + Σ_{v∈I} (|N(v)|−3) ≤ 6`.
Proposition 1 makes each summand nonnegative. Exhausting the integers by nested intervals shows that only finitely many possible pairs are missing and only finitely many vertices have outdegree above three. Far enough along the positive tail every possible pair has an orientation and every outdegree equals three.

For each site i in that tail record a triple sᵢ of bits. Bit d, where 1 ≤ d ≤ 3, is one if i → i+d and zero otherwise. Every eleven consecutive triples satisfy the following finite constraints, after indexing from zero.

1. For each i from 3 through 10, the number of one bits in sᵢ equals the number of edges entering i from the three sites to its left. These are precisely the orientations with outdegree three.
2. At i = 6 and i = 7, the number of strict second neighbors is three. All bits used in these calculations are present. For the lowest possible starting point of a relevant edge the minimum index is i−6; for the highest it is i+3. The numerical labels of the endpoints can exceed 10, but the orientations of all necessary edges are encoded.

The included exhaustive certificate enumerates the eight choices for each of the first three triples, then appends only those triples satisfying rule 1. As soon as the bit at i+3 becomes available, the code computes the union of the outneighborhoods of the three successors of i, subtracts the entire first outneighborhood, and enforces rule 2. There are 140416 surviving nine-triple words, 3904 ten-triple words, and 16 eleven-triple words. Every surviving eleven-triple word has s₃ through s₈ all equal to 000 or all equal to 111. Run `python3 windows.py` to check the full enumeration. Overlapping windows force a single orientation for every edge sufficiently far to the right. A cut lying fully inside that tail can then be crossed in only one direction, contradicting strong connectivity. ∎

The original question for arbitrary finite arc length remains open in this note. Anderson, Nightingale and Richardson, *Variations on Seymour’s Conjecture* (2002), Lemma 4.2, gives the weak second-neighborhood inequality at every vertex of a finite two-out-regular digraph. The proof of Proposition 1 uses the equality assumption to obtain a stronger structural conclusion. [Previous result](https://www.math.ru.nl/OpenGraphProblems/TimV/Variations%20on%20Seymour%27s%20Conjecture.pdf). [Original question and retracted answer](https://math.stackexchange.com/q/4941096).

Halkiewicz’s Theorem 3.2 gives the finite strongly connected degree-one classification under a nonpositive second-neighborhood excess. The singleton-successor observation here also handles the infinite case by the return-path argument. [Halkiewicz, 2026](https://arxiv.org/abs/2601.21563).
