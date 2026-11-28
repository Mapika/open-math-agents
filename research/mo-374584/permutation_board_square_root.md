# Exact permutation-board maximizers within a square-root deficit of full density

Let $X_A$ count the hits of a uniform permutation on $a$ marked cells of an $n$ by $n$ array. Assume $2\le r\le a\le n$ and put $N=n-r$ and $g=n-a$. A partial diagonal is a set of $a$ marks in distinct rows and columns.

**Finite theorem.** The partial diagonals are exactly the maximizers of $\Pr(X_A\ge r)$ in each of these ranges:

* $r\ge3$ and $N\ge80$, for every $a$;
* $r=2$, $N\ge1$ and $g\ge 1+3\sqrt N$.

The constants are sufficient bounds. The second range permits $a/n\to1$. For the local operation used in the proof, the order $\sqrt n$ is sharp: for every $t\ge2$ and $0\le g<t$, there is a board of order $n=t^2+t+1+g$ and deficit $g$ such that splitting its unique largest line strictly decreases the two-hit tail.

Harris asked for the limiting maximum. The earlier finite proof gave eventual uniqueness at fixed $r$ and fixed density below one, and at full density for fixed $r\ge3$. We use its splitting identity, a consequence of the classical rook-hit formula. The estimate below gives explicit uniformity and an obstruction to further improvement by the same local move. [Harris’s question](https://mathoverflow.net/questions/374584/number-of-cells-in-array-covered-by-a-random-permutation) · [Earlier finite result and splitting identity](https://github.com/Mapika/open-math-agents/blob/3ddc55cbd024834e815cf2ea5911e7df6ebbed57/research/mo-374584/permutation_board_finite.md) · [Mendelsohn’s rook-hit formula](https://doi.org/10.4153/CJM-1956-027-7)

## Counting swaps from one hit to zero

Choose a line of largest degree $D\ge2$ and move one mark into an empty parallel line while preserving the other coordinate. Transpose to make these lines rows. Fix a partner mark in the old row. Delete the two rows and the columns of the moved mark and partner. On the resulting board fix any matching of $s=r-2$ marks and delete its rows and columns. The residual board $C$ has order $N=n-r$. Let $b$ be its number of marks and $\Delta$ its largest line degree. We have $b\le a-r\le N$, $\Delta\le D$, and $b\le a-D-s$, because the selected line and the $s$ distinct matching marks have all been deleted. Hence
$$b+\Delta\le N+2-g,\qquad 2\Delta\le N+2-g.$$
The second inequality uses $\Delta\le b$.

Let $p_i=\Pr(X_C=i)$. If $b=0$, then $p_0=1$ and $p_1=0$. Otherwise write $d_i,e_j$ for the row and column degrees of $C$. Given a permutation whose unique hit is $(i,j)$, exchange row $i$ with another row, retaining exchanges with zero hits after the swap. The rows whose images are marked in row $i$ form a set of size $d_i$. The rows marked in column $j$ form a set of size $e_j$. Both sets contain $i$, and outside their union a swap creates no new mark. At most $d_i+e_j-1$ choices are therefore forbidden. Given an output permutation and the location of the erased hit, the swap partner is determined as the row which now takes column $j$. Thus an output with zero hits has at most $b$ incoming swaps. With $x_+=\max(x,0)$, this gives
$$
 (N-\Delta+1)p_1\le b p_0 +\frac1N\sum_{(i,j)\in C}(d_i+e_j-\Delta)_+ . \tag{1}
$$
Indeed the probability that a given mark is the unique hit is at most $1/N$. A negative lower bound on the number of valid swaps still gives a valid inequality.

Each summand is at most $\Delta$ and at most $d_i e_j/\Delta$, the latter because $(\Delta-d_i)(\Delta-e_j)\ge0$. Summing the products over the full array gives $b^2$. The error in (1) is therefore at most
$$
\frac1N\min\{b\Delta,b^2/\Delta\}\le \frac{b^{3/2}}N\le\sqrt N .
$$
Consequently
$$
 (N-\Delta+1)(p_1-p_0)\le (1-g)p_0 +\sqrt N . \tag{2}
$$
Write $x=p_1-p_0$ and $T=N-\Delta+1\ge N/2$. Since $\mathbb E X_C=b/N\le1$ and every outcome with at least two hits contributes at least two, $2p_0+p_1\ge1$. Thus $p_0\ge(1-x)/3$. If $N\ge80$, (2) gives $x\le 2(1+\sqrt N)/N<1/4$ (the right side decreases for $N>0$). It follows that $p_0>1/4$ and $p_1<2p_0$.

If $g\ge1+3\sqrt N$, then $b\le a-r=N-g<N$, so the mean is strictly less than one and $p_0>(1-x)/3$. Suppose $x\ge0$. Substituting into (2), with $g>1$, gives
$$
\bigl(T-(g-1)/3\bigr)x < \sqrt N-(g-1)/3\le0 .
$$
The left coefficient is positive since $T\ge N/2$ and $g\le N$. This contradiction proves $p_1<p_0$, including equality in the deficit threshold.

## From the residual board to the extremizer

For each partner the change in the original tail has its sign determined by the difference of the probabilities of $s$ and $s+1$ hits on the board of order $n-2$. More precisely, the gain is their difference summed over all partners and divided by $n(n-1)$. This follows either from the rook-hit formula or by pairing permutations which exchange the old and empty rows. Conditioning further on each $s$-matching gives contributions proportional to $p_0-p_1/(s+1)$, each with the positive factor $1/(n-2)_s$: an outcome with exactly $s$ hits contains one such matching, and one with $s+1$ hits contains $s+1$ of them. Here $(m)_s$ denotes the falling factorial.

For $r\ge3$, $s+1\ge2$, and for the asserted $r=2$ range $s+1=1$. Thus each available matching contributes strictly positively, and every largest-line split has nonnegative gain. Every split removes at least one attacking pair without creating any. Immediately before the final split only the moved mark and its sole partner conflict. The other $a-2\ge s$ marks form a matching, so the final gain is strict. All partial diagonals have the same law by symmetry. This proves the theorem.

## A largest-line split that loses below the square-root scale

Mark all of a $t$ by $t$ square, and put $t+1$ further marks in a single additional row in columns outside the square. Use an $n$ by $n$ board with $n=t^2+t+1+g$ and $0\le g<t$. The extra row is the unique line of largest degree. Move any of its marks to any empty row. Every partner leaves the same $t$ by $t$ square in a board of order $M=n-2$. Its hit law is hypergeometric because the images of the $t$ square rows form a uniform $t$-subset of the columns. In particular
$$
\frac{\Pr(X=1)}{\Pr(X=0)}
=\frac{t\binom{M-t}{t-1}}{\binom{M-t}{t}}
=\frac{t^2}{M-2t+1}
=\frac{t^2}{t^2-t+g}>1 .
$$
The zero-hit probability is positive for all these parameters. The split identity at $r=2$ therefore gives a strict loss for this move. Choosing $g=t-1$ gives deficits asymptotic to $\sqrt n$. This example establishes sharpness for monotonicity of the local move; it leaves open the global maximizing board in that range.
