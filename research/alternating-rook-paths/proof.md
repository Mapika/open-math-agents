# The longest self-avoiding alternating rook path

On an $n$-by-$n$ board, adjacent moves of unit length must alternate between horizontal and vertical. The greatest possible number of distinct visited squares on a self-avoiding path is $1$ for $n=1$, $n^2-n+2$ for even $n$, and $n^2-2n+4$ for odd $n>1$. This proves David Wilson's formula in Giovanni Resta's sequence. Coordinates below start at zero. [OEIS A157615](https://oeis.org/A157615) · [registered statement](https://github.com/lefttosolve2/open-math-agents/pull/73859)

Daniel Zagaynov had already proved the entire even-board formula in his Lean submission on the corner-start variant earlier on 29 November 2026. His theorem OMA.even_ub permits an arbitrary start, and OMA.good_even supplies its sharp example. His odd-board result fixes the initial corner and has maximum one less than the unrestricted answer. We give a different even upper bound by marking vertices in the two diagonal paths; the odd argument handles arbitrary starting squares. [Zagaynov, proof of A157616, #77397](https://github.com/lefttosolve2/open-math-agents/pull/77397)

## The even upper bound

Write $n=2m$. Select every second square of the path, first those at even times, then those at odd times. Each subsequence is a simple path of diagonal unit steps, since two successive rook moves change each coordinate by one. Each subsequence stays in one checkerboard color. Reflection in a vertical axis interchanges the two colors, so it suffices to bound a diagonal path on the color whose two coordinates have the same parity. This projection was proposed by Robert Sheskey in the original discussion. [Sheskey, March 2009](https://groups.google.com/g/rec.puzzles/c/v4gMa11jqZk)

The vertices of this color are $A_{ij}=(2i,2j)$ and $B_{ij}=(2i+1,2j+1)$ for $0\le i,j<m$. A diagonal edge from $A_{ij}$ to $B_{uv}$ requires $u\le i$ and $v\le j$. Mark all $A_{ij}$ with $i+j>m-1$ and all $B_{ij}$ with $i+j<m-1$. There are $m^2-m$ marks, one per index off the antidiagonal. An edge with neither endpoint marked satisfies
$$m-1\le u+v\le i+j\le m-1.$$
Hence $(i,j)=(u,v)$ and $i+j=m-1$. There are exactly $m$ such edges. At most two edges of a simple path meet each marked vertex, and each unmarked edge occurs at most once. Thus a nonempty diagonal path has at most $2(m^2-m)+m+1$ vertices. The same bound holds for the empty path. Adding the two subsequences proves the claimed bound $4m^2-2m+2$.

## The odd upper bound

Write $n=2m+1$, $m\ge1$. Every four consecutive squares visit all four coordinate-parity pairs. Indeed the successive steps toggle alternating parity bits. Each disjoint group of four therefore consumes one of the $m^2$ odd-odd squares. The path has at most $4m^2+3$ squares. This four-color observation appears in the published solution to a cyclic version of the problem. [2009 IMO shortlist, C6](https://www.imo-official.org/assets/documents/problems/2009/IMO2009SL.pdf)

## Constructions

Leroy Quet posed the problem. Participants including David Cullen and “quasi” described zigzag and recursive constructions in 2009. Velleman and Wagon illustrate spirals for both parities in their book and also mention a back-and-forth construction for odd boards. Pratt's integer programming extended Resta's numerical entries through $n=18$. We give the moves and endpoint checks to establish the lower bounds for all sizes. [Original discussion](https://groups.google.com/g/rec.puzzles/c/v4gMa11jqZk) · [Velleman and Wagon, *Bicycle or Unicycle?*, §16, Fig. 16.9](https://stanwagon.com/public/VellemanWagonBookSampler.pdf) · [OEIS](https://oeis.org/A157615)

On an even board the path starts at $(0,0)$ with a horizontal step. For $n=2$ traverse three sides of the square. For $n\ge4$ use the following three pieces.

1. Cross between columns 0 and 1 once in each row $y=0,\ldots,n-2$, moving up one square after every crossing. End at $(1,n-1)$. This visits $2n-1$ squares.
2. Move right into column 2. Moving right between successive columns, cross between rows $n-1$ and $n-2$ once in each column $x=2,\ldots,n-2$, and stop in column $n-1$ at $(n-1,n-2)$. This visits another $2n-5$ squares.
3. Move down into $(n-1,n-3)$ and follow the path for $n-2$ after mapping $(x,y)$ to $(n-1-x,n-3-y)$. The new square board occupies columns $2,\ldots,n-1$ and rows $0,\ldots,n-3$.

These pieces are disjoint. The first piece ends with a vertical step, the second starts and ends horizontally, and the move into the third is vertical before its horizontal first step. The increment $4n-6$ equals the difference of $n^2-n+2$ at $n$ and $n-2$.

On the odd board visit the $m^2$ odd-odd squares as row centers, traversing their rows at heights $y=1,3,\ldots,2m-1$ alternately from left to right and from right to left. Start with $(0,1),(0,0),(1,0),(1,1)$. If the direction in a row is $e\in\{-1,1\}$, link consecutive centers by appending
$$(x+e,y),\quad(x+e,y-1),\quad(x+2e,y-1),\quad(x+2e,y).$$
After the last center in each row append $(x+e,y),(x+e,y+1),(x,y+1)$. Unless this is the last row, append $(x,y+2)$, the first center of the next row. Each link has horizontal, vertical, horizontal, vertical moves, with the final link stopping one step earlier. All coordinates are on the board. Within a row the inner even columns are distinct, and the points on row $y-1$ use just the intervening columns and the destination centers' columns. At a junction the bend uses boundary column 0 or $2m$ and the start center's column of the next row. The latter is precisely the center column omitted by that next row on its lower line. The same check covers the initial three-square lead-in; the terminal bend enters a fresh upper line. Consequently no square repeats. This description also works for $m=1$. There are three squares before the first center, four steps between each consecutive pair of centers and three squares after the last center, giving $4m^2+3$. The one-cell board is immediate.

The accompanying check.py generates both paths and verifies their length, simplicity, boundary coordinates and alternating unit steps through $n=100$.
