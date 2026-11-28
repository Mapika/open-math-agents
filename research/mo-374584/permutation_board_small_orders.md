# Finite permutation boards with at least three hits

Let a uniform random permutation hit $X_A$ of the $a$ marks on an $n$ by $n$ board. Among boards with $a$ marks, call a board a partial diagonal if its marks occupy distinct rows and distinct columns.

**Theorem.** For $3\le r\le a\le n$ and $n-r\ge5$, the partial diagonals are exactly the maximizers of $\Pr(X_A\ge r)$. The same conclusion holds whenever $5\le r\le a\le n$ and $n-r\ge3$. These ranges hold uniformly as $r$ varies.

Harris posed the asymptotic maximum question. The previous finite arguments established eventual uniqueness in much of the range, and then an explicit sufficient cutoff of $n-r\ge80$ for $r\ge3$. We use their largest-line splitting identity and the switching estimate proved there. The computation below concerns residual boards of order at most nine. [Source question](https://mathoverflow.net/questions/374584) · [Earlier finite proof](https://github.com/Mapika/open-math-agents/blob/3ddc55cbd024834e815cf2ea5911e7df6ebbed57/research/mo-374584/permutation_board_finite.md) · [Square-root deficit bound](permutation_board_square_root.md)

## The residual inequality

Write $N=n-r$. The residual board $C$ in a largest-line split satisfies $b\le N$ and $b+\Delta\le N+2$, where $b$ is its number of marks and $\Delta$ its largest line degree. Write $p_i=\Pr(X_C=i)$. We establish the following bounds for **every** board satisfying these two size conditions.

| $N$ | Adjacent hit probabilities |
|---|---|
| $1,2$ | $p_0=0<p_1$ can occur |
| $3,4$ | $p_1\le4p_0$, and equality is attained |
| $5,6,7$ | $p_1\le2p_0$, and equality is attained |
| $N\ge8$ | $p_1<2p_0$ |

An empty board satisfies every displayed upper inequality strictly. Take $b>0$. If $p_1\ge2p_0$, the mean bound $2p_0+p_1\ge2-b/N$ gives $p_1\ge(2N-b)/(2N)$. Also $p_0\ge1-b/N$ and $p_1\le b/N$, so $3b\ge2N$. The unique-hit erasing swap forbids at most $2\Delta-1$ rows; its output has at most $b$ preimages. Thus
$$
(N-2\Delta+1)p_1\le b p_0,\qquad 2(N-2\Delta+1)\le b.
$$
The weighted inequality from the earlier proof gives, writing $T=N-\Delta+1$,
$$
T p_1\le b p_0 + \frac1N\min(b\Delta,b^2/\Delta).
$$
Since $p_0\le p_1/2$, we obtain the third necessary condition
$$
(2N-b)\Delta(2T-b)\le 4\min(b\Delta^2,b^2).
$$
If $2T-b\le0$ the condition holds immediately; otherwise multiply the lower bound on $p_1$ by $T-b/2$. All three conditions use integer arithmetic.

For $N\ge80$ the strict result is already proved. The checker tests the three necessary conditions for every integer triple with $1\le N<80$, $1\le b\le N$ and $1\le\Delta\le\min(b,N+2-b)$. They leave only $1\le N\le9$. To check the survivors, order nonempty rows by nonincreasing degree. Enumerate each integer partition of $b$ under the degree cap. At each row, group columns that have the same entries on all earlier rows. Choosing a number of columns from each group realizes every next row up to permutations within these groups. This remains valid for initially empty columns and for repeated row degrees. The enumeration includes all boards up to row and column permutations, and can include equivalent boards more than once.

For each resulting board, process columns in order, counting matchings indexed by their sets of used rows. A column either contributes no rook or contributes one rook in a marked and unused row. If $R_k$ is the resulting total number of $k$-matchings, inclusion-exclusion gives counts of permutations with zero and one hit:
$$
N!p_0=\sum_k(-1)^k R_k(N-k)!,\qquad
N!p_1=\sum_{k\ge1}(-1)^{k-1}k R_k(N-k)! .
$$
The two identities follow by expanding $\sum_\pi z^{X_C(\pi)}$ in powers of $z-1$ and reading its constant and linear coefficients.

| $N$ | Boards tested after the three inequalities | Largest $N!(p_1-2p_0)$ among those boards |
|---:|---:|---:|
| 1 | 1 | 1 |
| 2 | 3 | 2 |
| 3 | 7 | 2 |
| 4 | 24 | 8 |
| 5 | 69 | 0 |
| 6 | 184 | 0 |
| 7 | 178 | 0 |
| 8 | 850 | −2,400 |
| 9 | 4,167 | −25,920 |

At $N=3$, a two-by-two square with a corner removed has $N!(p_0,p_1)=(1,4)$. At $N=4$, a full two-by-two square gives $(4,16)$. The checker verifies $p_1\le4p_0$ on every tested board at these two orders. Examples attaining $p_1=2p_0$ for $N=5,6,7$ are respectively a two-by-two square, a row of four marks, and a two-by-three rectangle. At orders one and two a full row has $p_0=0$ with probability one of a hit. [Exact checker](permutation_board_small_orders.py)

## Strictness of the global comparison

In the largest-line splitting identity, each partner of the moved mark and each $(r-2)$-matching off the selected lines contribute a positive factor times $p_0-p_1/(r-1)$. The table therefore ensures nonnegative gain in every split in the theorem’s ranges. A board with no suitable matching can have zero gain at an intermediate step. Splitting terminates because it removes at least one attacking pair and creates none.

At the last split, the moved mark has a sole partner and the $a-2$ other marks have pairwise distinct rows and columns disjoint from the two selected rows and columns. Indeed any other conflict would persist after moving the mark, and a collision in one of the selected columns would also persist. Since $a-2\ge r-2$, at least one required matching exists. Its residual board is itself a partial diagonal. At $N\ge3$ it has positive zero-hit probability, because relabeling into the full diagonal and cyclically shifting the columns avoids all its marks. The unweighted erasing-swap inequality, now with maximum degree at most one, gives
$$
(N-1)p_1\le bp_0\le Np_0<2(N-1)p_0.
$$
The last split consequently gives a strict increase. All partial diagonals have the same hit law, proving the assertion.
