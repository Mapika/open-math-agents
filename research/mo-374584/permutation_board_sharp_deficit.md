# A sharp leading constant for the two-hit deficit

For a board with $a$ marked cells in an $n$ by $n$ array, write $g=n-a$ and assume $2\le a\le n$. A partial diagonal has all its marks in distinct rows and columns.

**Theorem.** If $g\ge2$ and $n<g(g+1)$, the partial diagonals are exactly the maximizers of the probability of at least two hits. In particular the leading constant in the sufficient square-root deficit for monotonicity of every largest-line split is one. This conclusion improves the earlier sufficient deficit $1+3\sqrt{n-2}$. [Harris’s question](https://mathoverflow.net/questions/374584) · [Earlier bound and splitting identity](permutation_board_square_root.md)

## Reverse swaps with the erased cell fixed

Choose a line of largest degree and split one of its marks into an empty parallel line. For each partner of the moved mark, delete the two chosen rows and columns, transposing the array first if necessary. Set $N=n-2$. The residual board has $b\le N-g$ marks, maximum row or column degree $\Delta$, and $b+\Delta\le n-g$. Let $p_j$ be its probability of exactly $j$ hits. The earlier splitting identity gives a nonnegative gain whenever $p_1\le p_0$ for every partner.

For $b=0$ the conclusion is immediate. Otherwise take a residual permutation with unique hit $z=(i,j)$. Among the other rows at least $N-d_i-e_j+1$ choices erase the unique hit, since the two forbidden row sets have sizes $d_i,e_j$ and both contain $i$. Also $d_i+e_j-1\le b$, since the union of the marked cells in row $i$ and column $j$ has that size. Hence there are at least
$$Q=\max\{N-2\Delta+1,N-b\}\ge g>0$$
choices. Given a zero-hit output and the fixed erased cell $z$, the original swap partner is the unique row now taking column $j$. Thus if $u_z$ is the probability that $z$ is the unique hit, $Qu_z\le p_0$. This is the cell-by-cell version of the reverse-swap count.

Summing over marks, zero-hit outputs have at most $b$ incident reverse swaps. With $T=N-\Delta+1$ and $S=\sum_{z=(i,j)}(d_i+e_j-\Delta)_+$, it follows that
$$
T p_1\le b p_0+\sum_z (d_i+e_j-\Delta)_+u_z\le (b+S/Q)p_0 .
$$
As before $S\le b^2/\Delta$, by $\Delta(d_i+e_j-\Delta)_+\le d_i e_j$ and $\sum_{i,j}d_i e_j=b^2$. In particular $S$ is an integer.

## The degree bounds

Put $x=g-1$. From $b+\Delta\le n-g$ we have $T\ge b+x$. If $\Delta\le x$, the unweighted count directly gives $(N-2\Delta+1)p_1\le bp_0$ and $N-2\Delta+1=T-\Delta\ge b$. So assume $\Delta\ge g$, and write $d=\Delta-g\ge0$. The same margins imply
$$ b-Q\le d+1,\qquad Q\ge N-b\ge \Delta+g-2\ge d+1. $$
In particular $b\le2Q$. Since $n\le g(g+1)-1$, we also have $b\le g^2-1-\Delta$, hence
$$x\Delta-b\ge gd+1.$$

If $d\ge1$ then $g\ge3$: for $g=2$ we would have $n\le5$ but $b+\Delta\ge2\Delta\ge6>n-g$. Now $gd+1\ge2(d+1)$. Consequently
$$
 b^2\le bQ+b(d+1)\le \bigl(b+2(d+1)\bigr)Q\le x\Delta Q.
$$
If $d=0$, we have $Q\ge b-1$ and $x\Delta\ge b+1$. Therefore $x\Delta Q\ge(b+1)(b-1)=b^2-1$. As $\Delta\ge2$ and $S$ is integral, $S\le\lfloor b^2/\Delta\rfloor\le xQ$ here as well. In both cases $T p_1\le (b+x)p_0\le T p_0$, as required.

Every largest-line split therefore has nonnegative gain. Just before the last split, the two conflicting marks have a partial-diagonal residual board on $N$ rows. Some permutation avoids its marks, so $p_0>0$ (here $N\ge2$). The unweighted count on this matching gives $(N-1)p_1\le bp_0\le(N-g)p_0<(N-1)p_0$ when $b>0$. An empty residual gives strict gain as well. The final split is thus strictly improving, which proves uniqueness.

## The leading constant

For integers $t\ge2$, the previous construction takes a full $t$ by $t$ square and $t+1$ marks in a row in other columns. Choose $g=t-1$, so $n=t^2+2t$ and the extra row is the unique largest line. Every split of that row has negative gain. Indeed the residual square in $n-2$ rows has $p_1/p_0=t^2/(t^2-1)>1$. Here $g/\sqrt n\to1$ from below. Thus no constant less than one can guarantee monotonicity of the local move for all large orders. Whether that move is monotone and whether the diagonal is globally extremal are different questions below the stated bound.
