# When the partial diagonal really maximizes permutation hits

For a set of $a$ cells in an $n$ by $n$ board, let $X$ count its hits by a uniformly random permutation. A *partial diagonal* means any $a$ marked cells in distinct rows and columns. Fix an integer $r\ge2$. Assume $r\le a\le n$.

**Finite theorem.** A partial diagonal maximizes $\Pr(X\ge r)$ whenever $r(a-r)\le(r-1)(n-r)$.

**Eventual uniqueness.** For each fixed $\alpha<1$, and all sufficiently large $n$, the only maximizing boards for $r\le a\le\alpha n$ are partial diagonals. For $r\ge3$ this holds for every $r\le a\le n$, with a threshold depending only on $r$. At $r=2,a=n$, the full diagonal loses at every odd $n\ge3$.

David Harris asked for the asymptotic maximum. Our [earlier argument](https://github.com/Mapika/open-math-agents/blob/83ae6936104417ac4d9051cb15eb62dc98ed7d51/research/mo-374584/permutation_board_hits.md) gave its Poisson limit and the odd-order exception. The assertions here concern the actual finite maximum. They use the classical rook-hit expansion. [Harris](https://mathoverflow.net/questions/374584/number-of-cells-in-array-covered-by-a-random-permutation) · [Mendelsohn](https://doi.org/10.4153/CJM-1956-027-7)

## Splitting one line

Pick a row of maximum degree among all rows and columns, transposing the board if the chosen line is a column. If its degree $D$ exceeds one, an empty row exists since $a\le n$. Move one mark from the chosen row into the empty row, keeping its column. This destroys $D-1$ attacking pairs and creates none. Iterate until the marks form a partial diagonal.

For each of the $D-1$ possible partners in the old row, delete the old and new rows and the two marked columns to form a board $B$ of order $n-2$. Write $X_B$ for its random hits. The gain in the upper tail from splitting that line is exactly
$$
\frac1{n(n-1)}\sum_{\rm partners}
  \bigl(\Pr(X_B=r-2)-\Pr(X_B=r-1)\bigr).
$$
Indeed, for each $k$, the newly admitted $k$-rook subsets contain the moved mark and exactly one partner. The other $k-2$ marks form any matching of $B$. Previously admissible subsets remain admissible under the natural correspondence. In the rook-hit generating function $\mathbb E z^X=\sum_k R_k(z-1)^k/(n)_k$, this gives the difference $(z-1)^2\sum_B\mathbb E z^{X_B}/(n(n-1))$. Sum its coefficients in degrees at least $r$.

Put $s=r-2$. For each $s$-rook matching $M$ of $B$, delete its rows and columns to get $C_M$ of order $N=n-r$. Conditioning on those $s$ permutation entries counts an outcome with $s$ hits once and one with $s+1$ hits exactly $s+1$ times. Thus the summand above has the sign of the sum over $M$ of
$$
\Pr(X_{C_M}=0)-\frac{1}{s+1}\Pr(X_{C_M}=1),
$$
each with the same positive factor $1/(n-2)_s$. Empty sums are allowed. If $N=0$ the residual board has zero hits. Otherwise $C_M$ has at most $a-r$ marks. Its mean is at most $(a-r)/(n-r)$. The bounds $\Pr(X=0)\ge1-\mathbb E X$ and $\Pr(X=1)\le\mathbb E X$ give the finite theorem.

## Limits for boards with a linear number of marks

Consider any sequence of boards of order $N\to\infty$ with $b\le N$ marks. Pass to a subsequence along which $b/N\to\beta$ and the degrees of *all rows and columns together*, in decreasing order and divided by $N$, have coordinatewise limits $p_1,p_2,\ldots$. Then $\sum_i p_i\le\beta$. Indeed, the top $K$ lines double-count at most $\binom K2$ cells. Put $\lambda=\beta-\sum_i p_i$. The limit hit law is that of independent Bernoulli variables with parameters $p_i$ plus an independent Poisson variable of mean $\lambda$.

Here are details for this limit, including overlapping heavy rows and columns. For fixed $j$ give an ordered $j$-tuple of marked cells mass $N^{-j}$. Its total mass tends to $\beta^j$. The mass of tuples with pairwise distinct rows and columns is $j!R_j/N^j$. Fix $K$ and discard cells lying in two of the top $K$ lines. At most $\binom K2$ cells are discarded and the lost tuple mass is $O_j(K^2/N)$. Give each remaining cell of a top line its line label, and give every other cell label zero. Permit unlimited zero labels and at most one of each positive label. The limiting mass under this rule is
$$
j![t^j]\exp((\beta-\textstyle\sum_{i\le K}p_i)t)\prod_{i\le K}(1+p_i t).
$$
The rule still permits collisions on lines outside the top $K$. For $j\ge2$, summing over pairs of positions bounds their mass by $\binom j2 \sum_{\ell>K}d_\ell^2/N^2$, since $b\le N$. This is at most $2\binom j2 d_{K+1}/N$, where $d_i$ are the original sorted degrees. The bound tends to zero on taking $N\to\infty$ then $K\to\infty$, since $\sum p_i<\infty$. For $j=0,1$ there are no collisions.

Consequently $R_j/(N)_j$ tends to $[t^j]\exp(\lambda t)\prod_i(1+p_i t)$. The product converges uniformly on bounded disks because $\sum p_i<\infty$. Also $R_j/(N)_j\le1/j!$ for $j\le N$, with the other coefficients taken as zero. The rook-hit generating functions therefore converge locally uniformly after substituting $t=z-1$. Their constant and linear coefficients converge to the zero- and one-hit probabilities of the stated law. Whenever $p_1<1$ their limiting ratio is
$$
\frac{\Pr(X=1)}{\Pr(X=0)}=\lambda+\sum_i\frac{p_i}{1-p_i}.
$$
The denominator is positive since $\sum p_i$ is finite.

## Why splitting a largest line works

Suppose a residual board $C_M$ from a maximum-degree split failed the strict comparison $\Pr(X_{C_M}=1)<(r-1)\Pr(X_{C_M}=0)$ at arbitrarily large orders in the asserted range. Take a subsequence with $a/n\to\gamma$, $D/n\to\delta$ and with the degree limits above. All $D$ marks of the selected line have been deleted. The remaining board has maximum degree at most $D$. Hence $\beta\le\gamma-\delta$ and $p_1\le\delta$. In particular $p_1\le\min(\delta,1-\delta)\le1/2$. If $\delta=1$ the limit is identically zero hits. Otherwise the limiting one-hit to zero-hit ratio is at most
$$
\frac{\beta}{1-\delta}\le\frac{\gamma-\delta}{1-\delta}\le\gamma.
$$
This is strictly below $r-1$ whenever $\gamma\le\alpha<1$ or $r\ge3$. Positivity of the limiting zero-hit probability contradicts the assumed failure. This compactness argument is uniform over the split, its partner, the matching, and the board.

Every split consequently has a nonnegative gain. The last split has a strictly positive gain if one started off the partial diagonal. Immediately before it, the only conflict is between the moved mark and one partner, since all marks after the move are disjoint and the old row retains at most one mark. The residual $B$ consists of $a-2\ge s$ mutually nonattacking cells, so it has an $s$-matching. Its strict comparison contributes positively. This proves uniqueness.

For completeness in the excluded corner, coalescing two marks of the full diagonal gives $B$ a full diagonal of order $n-2$. The zero- and one-hit probabilities there differ by $(-1)^{n-2}/(n-2)!$ by the derangement formula. Reversing the split gains $1/n!$ at every odd $n$.

[Exact finite checks](permutation_board_finite.py)
