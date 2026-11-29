# A positive proportional gap for Neder’s polyomino conjecture

Let $D(n)$ be the maximal number of pairwise noncongruent free polyominoes in a square dissection, and $U(n)$ the maximal number of distinct free types with total area $N=n^2$. Let $\lambda$ denote the square-lattice site-animal growth constant. All logarithms are natural. There exists a constant $1<\gamma<\lambda$ such that

$$
\frac{2\log 4}{5}
\le \liminf_{n\to\infty}\frac{D(n)\log N}{N}
\le \limsup_{n\to\infty}\frac{D(n)\log N}{N}
\le \log\gamma
< \log\lambda
= \lim_{n\to\infty}\frac{U(n)\log N}{N}.
$$

In particular, a positive fraction of the unrestricted optimum is lost on all sufficiently large squares. Both $D(n)$ and $U(n)-D(n)$ have order $n^2/\log n$. [Original conjecture, A144876](https://oeis.org/A144876)

Shiva Pochampally previously disproved attainment by using two shapes that each force a pair of monomino tiles, followed by an area-preserving exchange. The bounds here address the size of the resulting loss. [Earlier disproof](https://github.com/lefttosolve2/open-math-agents/pull/72234)

**The unrestricted count.** Write $u_k$ for the number of free polyominoes of area $k$. Each free type corresponds to between one and eight translation types, so the classical site-animal growth-constant theorem gives $u_k^{1/k}\to\lambda>1$. For a catalogue with at most $C b^k$ types of size $k$, with $b>1$, every family of distinct types of total area $N$ has at most

$$
O(b^s)+N/s
$$

members: sum the catalogue for sizes up to $s$, and count the larger members by area. Taking $s=\lfloor(\log N-2\log\log N)/\log b\rfloor$ bounds the limsup of its maximal count times $\log N/N$ by $\log b$. Apply this for each $b>\lambda$ to obtain the unrestricted upper estimate. For the lower estimate choose $1<b<\lambda$ and $k=\lceil\log N/\log b\rceil$. Eventually $u_k\ge b^k\ge N$. Take $\lfloor N/k\rfloor$ distinct size-$k$ types. When the remainder is positive, enlarge the area of the collection by replacing one type with a single longer bar of size $k+(N\bmod k)$. This proves the unrestricted limit upon letting $b$ increase to $\lambda$. The size-$k$ catalogues count connected square-lattice site sets, allowing holes. [Madras, Sections 2–3](https://arxiv.org/pdf/math/9902161)

**The dissection upper bound.** Use the local pattern requiring the four axial neighbors of the origin to be occupied and the origin to be vacant. It is a proper site-animal pattern: the eight-cell square frame has the pattern, and arbitrarily long exterior tails preserve it. Each translate specifies a different vacant center. In a tile belonging to a square dissection the four neighbors force that center to lie on the board. Its covering piece has no available neighbor and thus consists of that one cell. Two centers in a single tile would force two congruent monominoes. Consequently every possible dissection tile has at most one occurrence of the pattern, in every orientation.

Madras’s pattern theorem (Theorem 2.1 and Proposition 3.1, unit weights and size by sites on the square lattice) gives $\eta>0$ such that the translation types of size $k$ containing at most $\eta k$ occurrences have exponential limsup strictly less than $\lambda$. For all large $k$ this includes the types with at most one occurrence. Passing to free types can only decrease the count. Choose $\gamma>1$ strictly between the larger of one and this limsup and $\lambda$. The catalogue of eligible shapes then has at most $C\gamma^k$ types at each size. The upper estimate follows from the counting bound above. [Madras, *A Pattern Theorem for Lattice Clusters*](https://arxiv.org/pdf/math/9902161)

**An explicit dissection lower bound.** Take the smallest odd $L\ge\log N/\log4$ and use $\lfloor n/5\rfloor\lfloor n/L\rfloor$ blocks of size $5\times L$ in a rectangle anchored at a board corner. In each column of a block cut the five cells into a bottom segment of length $a_i$ and a top segment of length $5-a_i$, where $a_i\in\{1,2,3,4\}$. The union of the bottom segments is connected by its bottom row, and the other piece is connected by its top row.

Consider nonconstant words $a=(a_1,\ldots,a_L)$ modulo reversal and componentwise complementation $a_i\mapsto5-a_i$. There are at least $(4^L-4)/4$ orbits, enough to choose one per block for every sufficiently large $n$, since $4^L\ge N$ and the number of blocks is at most $N/(5L)$. Within a block the two pieces have unequal areas because $5L$ is odd. Between blocks congruence would require equal column lengths up to reversal after selecting one of the two sides, since the bounding box has its unique long axis of length $L>4$. That would give the same word orbit. Each nonempty leftover strip is taken as a single rectangle: one has full height $n$ and width $n\bmod L$, the other has width $L\lfloor n/L\rfloor$ and height $n\bmod 5$. When both strips occur the second has both dimensions strictly below $n$. All word pieces are nonrectangular. This gives at least $2\lfloor n/5\rfloor\lfloor n/L\rfloor$ different pieces, which proves the stated lower bound.
