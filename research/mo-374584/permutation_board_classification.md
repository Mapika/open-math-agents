# Finite maxima for at least three hits on a permutation board

A board is a set of $a$ marked squares in an $n$ by $n$ array, with $3\le r\le a\le n$. A permutation succeeds if at least $r$ of its squares are marked. We count successful permutations, so dividing all counts by $n!$ gives probabilities. A partial diagonal has all marks in distinct rows and columns. Write $N=n-r$.

**Classification.** The partial diagonals are the unique maximizers up to row and column permutations for every $3\le r\le a\le n$, with exactly one family of exceptions. When $a=n$ and $r=n-1$, the maximum is two successful permutations, attained precisely by boards with one conflicting pair. In every other case the maximum is $D(n,a,r)$ below.

For a partial diagonal the exact count is
$$D(n,a,r)=\sum_{h=r}^a\binom ah\sum_{j=0}^{a-h}(-1)^j\binom{a-h}{j}(n-h-j)!.$$
Indeed, choose the $h$ hits and exclude hits on all remaining marked squares by inclusion–exclusion. This formula only uses the classical rook-hit identity. [Mendelsohn](https://doi.org/10.4153/CJM-1956-027-7)

## Large ranges and the three boundary orders

The [finite switching theorem](permutation_board_small_orders.md) establishes strict optimality of partial diagonals whenever $N\ge5$, and also when $N\ge3$ and $r\ge5$. It supplies no condition on the deficit $n-a$ beyond $a\le n$. This leaves four pairs $(r,N)$ with $N=3,4$, and the boundary orders $N=0,1,2$.

Call two distinct marks that share a row or column a conflicting pair. Such a pair cannot appear together in a successful permutation.

* If $a=r$, every mark must be hit. A partial diagonal gives $N!$ successes and every board with a conflict gives zero. This also covers $N=0$.
* Suppose $N=1$ and $a=n$. The diagonal has one success. On a board with a conflicting pair, an $(n-1)$-subset of hits must omit one member of that pair. Each choice extends uniquely, so there are at most two successes. The bound is attained exactly when the board has just one conflicting pair. Indeed, both possible deletions must remove all conflicts, which forces every conflict to contain both members of the chosen pair. Conversely, deleting either member then gives a matching, and the two completions are different. Such boards exist by moving one end of a full diagonal into its neighbor's row.
* Suppose $N=2$ and $a=n-1$. The same two deletions each leave an $(n-2)$-subset, now with two completions. A board with a conflict therefore has at most four successes. The partial diagonal gives $n$ successes, namely the identity and the $n-1$ transpositions involving the unmarked index, after relabeling rows and columns. Here $n\ge5$.
* Suppose $N=2$ and $a=n$. The exact best count on a board with a conflict is $2n-2$. To see this, form the graph on the $n$ marked cells with an edge for each conflict, and let $c_j$ be the number of $j$-element vertex covers (sets meeting every edge). Every pair of deletions that leaves compatible marks contributes two extensions, and every single deletion that leaves compatible marks contributes one. A permutation with $n-1$ hits is counted $n-1$ times in the pair sum. A conflicting board has no permutation with $n$ hits. Its successful count is consequently $2c_2-(n-2)c_1$. A single conflict edge gives $c_2=2n-3$ and $c_1=2$, yielding $2n-2$, and the one-conflict construction above realizes it. If the graph has two disjoint edges, then $c_1=0$ and $c_2\le4$. If every two edges intersect, its nonisolated part is a star or a triangle: for two edges sharing a center, an edge avoiding that center must join their two other ends, and no further distinct edge can then meet all three. For a star with $d\ge2$ edges, $c_1=1$ and $c_2=n-1+\mathbf1_{d=2}$, giving at most $n+2$. For a triangle, $c_1=0$ and $c_2=3$. As $n\ge5$, these cases give at most $2n-2$, strictly below the full diagonal's $1+\binom n2$.

## The remaining finite comparisons


Each entry below is the count on a partial diagonal followed by the maximum over boards containing a conflicting pair. Columns within each row run through $a=r,r+1,\ldots,n$.

| $r$ | $N$ | Success counts for each $a$ |
|---:|---:|---|
| 3 | 3 | 6/0, 18/12, 36/30, 56/54 |
| 3 | 4 | 24/0, 78/48, 162/132, 272/246, 407/382 |
| 4 | 3 | 6/0, 22/12, 52/38, 92/82 |
| 4 | 4 | 24/0, 96/48, 236/168, 456/376, 771/676 |

As a check on the conflict-graph count for $N=2$, $a=n$, the values $n=5,6,7$ give $11/8$, $16/10$, and $22/12$ respectively. All finite comparisons are strict.

The [exact enumeration](permutation_board_finite_corners.py) generates every board up to permutations of the columns after ordering the rows by degree. A column is stored as its set of occupied rows. When adding a row, it suffices to choose how many columns of each existing type receive a mark, since columns of the same type may be permuted. Sorting the resulting columns preserves every board up to relabeling. Starting with empty columns and ranging over all row-degree partitions of $a$ therefore covers every board. Counting nonattacking subsets of marks by size gives the rook numbers $R_k$. Every such subset belongs to $(n-k)!$ permutations. The number of successes is
$$\sum_{k=r}^a (-1)^{k-r}\binom{k-1}{r-1} R_k (n-k)!,$$
by binomial inversion. The computation compares this integer to the matching-board count for each parameter triple.

Harris's original question asked for the asymptotic maximum for fixed $r\ge2$. Its [Lean proof](https://github.com/lefttosolve2/open-math-agents/pull/42820) covers $r=2$ as well. The classification here concerns finite boards at thresholds $r\ge3$. The [two-hit square-root bound](permutation_board_square_root.md) treats a separate part of the finite $r=2$ problem. [Harris's question](https://mathoverflow.net/questions/374584)
