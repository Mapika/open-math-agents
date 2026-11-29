# Counting Hardin’s square arrays with one clockwise increase

Let $a(n)$ count $(n+1)\times(n+1)$ arrays on $\{0,1,2,3\}$ in which the six cyclic entries around each contiguous $2\times3$ or $3\times2$ rectangle have exactly one strict clockwise increase. For every $n\ge8$,
$$a(n)=100a(n-3).$$
The first seven terms are $256,1060,5136,32920,118936,484704,3270240$. This proves both conjectures proposed in 2018 by Colin Barker for R. H. Hardin’s 2012 sequence. Hardin also tabulated the rectangular problem. [A206198](https://oeis.org/A206198) · [A206206](https://oeis.org/A206206) · [Registered statement](https://github.com/lefttosolve2/open-math-agents/pull/55129)

## A unit-face description

Use coordinates $0\le i,j<n$ for the $n^2$ unit square faces. For a directed edge from color $x$ to $y$ define its cost to be $(x-y)\bmod4$ in $\{0,1,2,3\}$. On a clockwise boundary the sum of costs equals four times the number of strict increases, by telescoping $x-y$. Let $q_f$ denote the number of increases around one unit face. For adjacent unit faces $f,g$ the enclosing rectangle’s clockwise cost, divided by four, equals
$$q_f+q_g-\mathbf1_{\text{shared edge has unequal colors}}.$$
Thus when $n\ge2$ every $q_f\le2$. If $q_f=2$, the adjacent $g$ must have $q_g=0$ and their shared edge must have unequal colors. A zero-increase face is constant, so this cannot occur. Each face is consequently **constant** ($q_f=0$) or **active** ($q_f=1$). Constant faces cannot be adjacent. An interior edge has unequal colors precisely when both its incident faces are active.

We will count fillings of a proposed set of constant faces. Reject any adjacent constants. Form the graph whose vertices are the active faces, with edges between side neighbors. At every active face on the outer boundary attach one port for each exposed side. Each internal graph edge has two costs in $\{1,2,3\}$, one seen from each incident face, with sum four. Each port has a cost in $\{0,1,2,3\}$. At each active vertex all its incident costs sum to four. All primal edges at constant faces have cost zero. Such assignments correspond to exactly four colorings each: fixing the color of the top-left vertex, integrate edge differences modulo four. Each unit-face sum is zero modulo four, so the color is independent of path on the rectangular grid (or fill the first row, then successive rows using the four-edge identity). Conversely the prescribed face and shared-edge costs imply the required rectangle condition. The factor four is taken once per board.

Here is an exact count in a connected component of the active graph, with $v$ vertices and $e$ edges. All port costs sum to $4(v-e)$.

* If $e>v$ no assignment exists. When $e=v$ the port costs all vanish. A degree-one vertex cannot receive four on its single graph edge. Thus a feasible unicyclic component is a cycle and has exactly three assignments, obtained by propagating an initial edge cost.
* Otherwise the component is a tree. Give its ports weights in $\{0,1,2,3\}$ with total four. Every leaf of a tree with an edge must receive positive weight on its ports. This condition suffices: after cutting an edge, the weight $w$ of ports on one side satisfies $1\le w\le3$, since both sides contain a leaf. The cost at that side of the edge is forced to be $4-w$, by summing its vertex equations. These forced values satisfy each vertex equation, since the branches off that vertex partition the other ports. For a singleton tree only the port sum matters.

Consequently a vertex with $b$ ports contributes $(1+x+x^2+x^3)^b$, subtracting $1$ at each leaf. The tree weight is the coefficient of $x^4$ in the product. At a singleton the optional subtraction does not affect this coefficient. Multiply the component weights and the global four. In particular subdividing an edge by any sequence of degree-two portless vertices preserves the count, by unique propagation of a chosen endpoint cost.

## The local computation

Encode the constant faces by ones. Every valid $7\times7$ face window has one of 32 masks. Each such mask has a unique phase $(s,d)$, $s\in\{-1,1\}$ and $d\in\mathbb Z/3\mathbb Z$, relative to its local origin: outside at most four exceptional cells its ones are precisely
$$i+s j\equiv d\pmod3.$$
All the exceptions lie within two units of both a horizontal and a vertical side (in the corner $3\times3$ boxes). The Hamming distance between any two distinct ideal phases in any $6\times7$ or $7\times6$ window exceeds eight.

These finite statements are checked by [atlas.cpp](atlas.cpp) and [count.py](count.py). The former enumerates the color array row by row, rejecting precisely the two new forbidden rectangles ending at the latest cell. Every assigned cell that closes a unit face appends one bit to the mask, testing equality of all four entries. It only enumerates at most $8\times8$ vertices; the 49 mask bits fit in an unsigned 64-bit integer. The latter program tries all six phases on every resulting mask and separately compares all ideal phases on each overlap.

Consider now any board with $n\ge7$. On adjacent $7\times7$ windows the phases agree after translation: otherwise their restrictions to the common overlap differ in more than eight cells, though at most four on either side can differ from the actual mask. Propagating through the connected array of window origins gives a single global phase. If a cell has distance at least three from both horizontal sides of the whole board, one can place it in the middle row of a window; the same holds for columns. Hence global exceptions occur only in the four global corner boxes. Moreover the exception pattern of each box is among the choices read from that corner of a local catalogue window of matching phase. The code constructs all candidate masks by taking independent corner choices. Not every gluing need be realizable; the exact component formula assigns zero to any impossible candidate. Duplicate masks are discarded before counting. For $n\ge40$, the untouched central $3\times3$ already determines the phase uniquely, and the four corner boxes are disjoint, so candidate masks are indexed without duplication by phase and the four choices. The corresponding list for $n+3$ uses exactly the same indexing: corner origins shift by multiples of three.

## Increasing the size by three

For $n\ge40$ take two corresponding masks at $n$ and $n+3$. By reflecting columns if needed we can assume $s=1$; the component weights and all neighbor and port counts are invariant under reflection. The phase after reflection is the same for both boards since their sizes are congruent modulo three. Write $k=i+j$. Exceptions can occur only for $0\le k\le4$, $|k-(n-1)|\le2$, or $2n-6\le k\le2n-2$. An adjacency of constant faces, if present, occurs next to a modified corner and persists on both boards. We may assume there is none.

Choose the four levels congruent to $d$ lying respectively in
$$
[6,8],\quad [n-1-8,n-1-6],\quad [n-1+6,n-1+8],\quad [2n-2-8,2n-2-6].
$$
Every face on those levels is constant, so the active graph splits into five regions. At size $n+3$ the four cuts translate by $0,3,3,6$ respectively. The first and last regions are unchanged up to translation from their own board corners, with identical ports.

In each of the two regions between an end cap and the central region, active faces occur in complete bands of two consecutive levels between successive constant levels. Every such band is a zigzag path. In the first region its two ends are on the top and left sides. Each side contains precisely two vertices of the band, one leaf and its neighbor, each carrying one port. They are all distinct because the levels are away from the corners. In the second region the opposite sides play the same role. Among the four port costs the two leaf costs must be positive and the total must be four. Subtracting one at each leaf leaves two units in four slots, so the band weight is $\binom53=10$. Increasing $n$ by three gives exactly one extra band in each region.

It remains to compare the central regions, where a component can meet the exceptional corners. Put $m=\lfloor n/2\rfloor$. Map their old rows $i\le m$ by $(i,j)\mapsto(i,j+3)$ and their old rows $i\ge m+1$ by $(i,j)\mapsto(i+3,j)$. Both translations increase the level by three. On the top part the old region can touch only the top and right sides, on the bottom part only the bottom and left: this follows from $|k-(n-1)|\le8$ and $n\ge40$. Their ports and corner defects therefore correspond exactly. The only missing rows on the larger board are $m+1,m+2,m+3$. All their central-region cells are away from the boundary and the corner boxes, and so are the two rows on either side of the cut.

In that neighborhood each active two-level band crosses the old cut in exactly one vertical edge, from $(m,j)$ to $(m+1,j)$ with $m+j$ the lower active level. In the new board the endpoints are $(m,j+3)$ and $(m+4,j)$. They are joined by the seven-edge path moving down, left, down, left, down, left, down. These are exactly the two cells of the band in each of the three missing rows. Distinct bands are separated by a constant level: the added vertices subdivide the crossing edges without any other incidences and have no ports. Thus every central component retains its weight, including zero weights.

The two additional independent bands multiply the number of colorings of each mask by $10^2$. This proves $a(n+3)=100a(n)$ for $n\ge40$ without any bound on the board size.

## Initial conditions and exact finite checks

The paired certificate enumerates the raw boards through seven faces per side. From seven faces onward it sums the component weights over all corner candidates. For $7\le n\le42$ this gives every remaining base comparison, checking $a(n)=100a(n-3)$ at $8\le n\le42$. At $n=1$ the condition is vacuous and there are $4^4=256$ boards. The first ten terms are
$$
256,1060,5136,32920,118936,484704,3270240,11893600,48470400,327024000.
$$
To reproduce, compile the local enumerator with a C++17 compiler and run the standard-library Python checker:

```sh
c++ -std=c++17 -O3 atlas.cpp -o atlas
python3 count.py ./atlas
```

Taking $a(0)=0$ for the generating series, the recurrence makes every coefficient of $(1-100x^3)\sum_{n\ge1}a(n)x^n$ vanish above degree seven. Substitution of the seven initial terms leaves
$$
4x(64+265x+1284x^2+1830x^3+3234x^4-7224x^5-5440x^6),
$$
as in the registered formula.
