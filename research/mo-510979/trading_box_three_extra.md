# Odd optimal trading schedules require at least three more pairs than boxes

**Theorem.** Suppose $n\ge5$ is odd and every token visits every box in $\binom n2$ trades. At least $n+3$ distinct unordered pairs of boxes trade, and at least $n+3$ distinct unordered pairs of tokens meet in trades. The box-pair bound is sharp at $n=5,7,9$.

The source asks for the minimum *number of trades*. The theorem is a necessary condition on schedules attaining its counting lower bound. Separately, explicit schedules attain the counting lower bound at both 19 and 23 boxes. [Original question](https://mathoverflow.net/questions/510979) · [Finite witnesses](trading_box_sparse.cert)

## Reducing an unbounded graph to at most six vertices

In an optimal schedule both tokens in each trade arrive somewhere new. Each token follows a Hamiltonian path in the graph of traded box pairs. Each vertex starts one path and ends one path. Each edge has zero net flow across all token paths, since a trade crosses it once in each direction.

The [degree-two path lemma](trading_box_degree_two.md) gives at least $n+2$ edges. Suppose equality holds. There are four vertices of degree three, numbered $0,1,2,3$. They induce $K_4$ with a nonempty matching deleted. The endpoints of the deleted edges are paired by paths with degree-two internal vertices. Call these paths the subdivided paths. Up to relabeling, there are just three cases.

| Deleted edges | Endpoint pairs of the subdivided paths |
|---|---|
| 01 | 01 |
| 01, 23 | 01, 23 |
| 01, 23 | 02, 13 |

Replace each subdivided path by one with a single internal vertex. This gives a simple graph $G_0$ with $h=5$ or $6$ vertices. We give a finite test on $G_0$ that rules out *all* original lengths.

On each original subdivided path choose the orientation from the degree-two lemma and write it as $a,v_1,\ldots,v_r,b$, $r\ge1$. Every token starting at $v_j$ for $2\le j\le r$ ends at $v_{j-1}$. Call these tokens extra. Adding their one omitted edge, directed from $v_{j-1}$ to $v_j$, closes each of their Hamiltonian paths into a directed Hamiltonian cycle. All internal vertices of degree two must be traversed consecutively along each subdivided path in that cycle. Suppressing the excess internal vertices therefore gives a directed Hamiltonian cycle of $G_0$. On the path on which the token started, its cycle goes from $a$ through the representative vertex to $b$. The added edge is internal, so closing the path does not change its flow on **any edge incident with a branch vertex**.

The remaining $h$ ordinary tokens start at the four branch vertices and the first internal vertex $v_1$ of each subdivided path. They finish at the four branch vertices and the last internal vertex $v_r$ of each such path. An ordinary token traverses all internal-to-internal edges: for $r\ge2$ their missing tokens are exactly the extra tokens just identified. Thus suppressing each internal string to its single representative gives a Hamiltonian path of $G_0$. A token starting at the representative must leave toward $b$; a token ending there must enter from $a$. If $r=1$ these statements still follow from the degree-two path lemma. A single token cannot start and finish at the same representative, since omitting both terminal edges would disconnect the token's path. The projected ordinary paths have distinct starts and distinct ends. All edges of $G_0$ correspond to branch-incident edges upstairs, so the signed flows of the ordinary paths and extra cycles sum to zero on every edge.

## Finite obstruction

Fix arbitrary reference directions for the edges, and represent a directed path or cycle by its vector of signed edge traversals. For each orientation of the subdivided paths, enumerate all eligible ordinary Hamiltonian paths. Choose one at each starting vertex, retaining only choices with distinct ending vertices. Let $F$ be minus the sum of their vectors. Give each unoriented Hamiltonian cycle of $G_0$ a reference direction with vector $C_i$. If an original schedule existed we would have
$$
F=\sum_i z_i C_i,\qquad h+\sum_i z_i\equiv1\pmod2,
$$
where $z_i$ is the number of extra cycles of type $i$ in the reference direction minus the number in the opposite direction. Indeed $n$ equals $h$ plus the total number of extra tokens, and taking a difference preserves the sum modulo two. If $z_i$ is positive, the reference direction of that cycle must agree with the chosen direction of at least one subdivided path. If $z_i$ is negative, its reverse must so agree.

These are finite tests, even though there is no a priori bound on the number of extra tokens. Each of the three graphs has at most two distinct unoriented Hamiltonian cycles. Each cycle has an edge that no other Hamiltonian cycle uses, so the value of $F$ on that edge fixes $z_i$, including its sign. The [standard-library Python certificate](trading_box_three_extra.py) enumerates vertex permutations and performs these integer comparisons directly.

| Case | Directed Hamiltonian paths | Unoriented Hamiltonian cycles | Choices with distinct starts and ends summed over path orientations | Choices passing all tests |
|---|---:|---:|---:|---:|
| One deleted edge | 28 | 2 | 64 | 0 |
| Two, same pairing | 32 | 2 | 144 | 0 |
| Two, different pairing | 24 | 1 | 26 | 0 |

Thus equality at $n+2$ is impossible. Exchanging the roles of each token and the box containing it gives another optimal schedule on the same number of objects, and its box-pair support is the original token-pair support. This proves both bounds. The same checker independently replays the finite witnesses using fixed box labels. At orders five, seven and nine they attain the counting lower bound with exactly eight, ten and twelve different box pairs, respectively.

## Exact minima at nineteen and twenty-three

Let $T(n)$ denote the minimum number of trades needed to visit all $n^2$ token–box pairs. The initial placement accounts for $n$ pairs. Each trade supplies at most two new ones, so $T(n)\ge n(n-1)/2$, as observed in the original question. The last two entries of the [certificate](trading_box_sparse.cert) attain equality.

| Boxes | Trades | Distinct incidences visited | Repeated arrivals |
|---:|---:|---:|---:|
| 19 | 171 | 361 | 0 |
| 23 | 253 | 529 | 0 |

Read each two-letter entry as a swap between two fixed, labelled boxes in chronological order, starting with token A in box A and likewise for the other letters. The checker records both arrivals after every swap. Since all incidences appear, $T(19)=171$ and $T(23)=253$. The search started with covering schedules longer than the lower bound. It removed a swap and searched for local replacements of two trades that preserve their final permutation while changing an intermediate visit. The certificates can be checked without running that search.

JetfiRex reported equality for 5, 7 and 9. Together with the earlier finite certificates at 11, 13, 15 and 17 and the construction for all orders one modulo four, this settles every odd order from 5 through 25 inclusive. Existence for every odd order remains open. [Earlier finite certificates](https://github.com/Mapika/open-math-agents/tree/bc395f80f709295139dc3abc1b1238d44c756bba/research/mo-510979) · [Construction for all orders one modulo four](trading_box_quarter_family.md)
