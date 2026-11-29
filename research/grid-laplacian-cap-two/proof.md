# The cap-two grid conjecture through side 16

For each square of side $1\le n\le16$, the number of integer Dirichlet functions whose discrete Laplacian lies in $\{0,1,2\}$ is $2^{\lfloor n/2\rfloor}$. Every solution at these sizes is invariant under all eight symmetries of the square. At $n=16$ the count is 256. These are exhaustive computational results for the cap-two conjecture in Alkauskas's OEIS entry. The displayed sequence A395110 counts the larger cap-three class. Alkauskas already gave the lower bound for every size and observed the symmetry of the constructed solutions. The general upper bound remains open. [Original problem](https://oeis.org/A395110) · [Registered statement](https://github.com/lefttosolve2/open-math-agents/pull/51346)

## Exhaustive count

The interior grid consists of $(i,j)$ with $1\le i,j\le n$, with zero values on the surrounding boundary. Write $L$ for its Dirichlet Laplacian matrix with diagonal 4 and coefficient $-1$ for each interior neighbor. We enumerate every integer vector $f$ with $0\le Lf\le2$ componentwise.

The discrete minimum principle gives $f\ge0$. For the upper bound set $u(i,j)=i(n+1-i)$ including on the surrounding boundary. There $u\ge0$, and the Laplacian of $u$ is 2 at every interior site when its own boundary values are included. Applying the minimum principle to $u-f$ yields
$$
 0\le f(v)\le B=\left\lfloor(n+1)^2/4\right\rfloor.
$$
Indeed, a superharmonic function with an interior minimum strictly below every boundary value must have the same minimum at all neighbors of a minimizer. Propagation would reach the boundary.

The program assigns sites by increasing $i+j$, breaking ties by increasing $i$. It prepares one inequality for each site $k$. Choose **any** nonnegative integer vector $w$, let $c=Lw$, and write $W=\sum_j w_j$. Symmetry of $L$ gives
$$
 0\le c^T f=w^TLf\le2W.
$$
Whatever values the unassigned entries $f_j$, $j>k$, take, the assigned prefix must satisfy
$$
 -B\sum_{j>k}\max(c_j,0)
 \ \le\sum_{j\le k}c_j f_j\ \le\
 2W-B\sum_{j>k}\min(c_j,0).
$$
The program checks $c_k>0$, subtracts the terms with $j<k$, and divides using integer ceiling and floor to obtain a closed interval for $f_k$.

Reverse Gaussian elimination on $L$ supplies trial multipliers designed to make $c_j$ small for $j>k$. Before use, each floating-point trial value is checked for finiteness, clipped to $[0,1]$, scaled by $2^{24}$, and rounded to an integer. The program reconstructs **all** entries of $Lw$ by integer arithmetic and retains the signed residual for every $j>k$ in the two bounds above. Thus floating-point rounding affects only which valid inequalities are generated.

When $k$ is the last assigned site in the stencil of $Lf(t)$, the corresponding original constraint restricts its interval once more. If $t=k$, the neighbor sum $s$ is known and $s\le4f_k\le s+2$. If $t\ne k$, write $s=4f_t-\sum_{j\sim t,\,j\ne k}f_j$. Then $s-2\le f_k\le s$. The search visits every integer in the intersection of these intervals with $[0,B]$. Every valid solution survives every necessary test. At a leaf all original stencils have been checked, so the leaf gives one valid solution, and distinct assignments give distinct leaves. The reflection and transposition tests take place only at leaves. These two operations generate all square symmetries.

## Reproduction

Build [count.cpp](count.cpp) with a C++17 compiler and run each supported size. The recorded outputs use GCC 13.3.0 on x86-64 Linux.

~~~sh
g++ -std=c++17 -O3 -Wall -Wextra -pedantic count.cpp -o count
for n in $(seq 1 16); do ./count "$n" || exit 1; done
~~~

[The full output](results.txt) reports the node count, the total and the number of asymmetric leaves. The counts for $n=1,\ldots,16$ are $1,2,2,4,4,8,8,16,16,32,32,64,64,128,128,256$, with zero asymmetric leaves in every case. The leaf counts are independent of the trial multipliers. Search-tree sizes can depend on the trial arithmetic.

All constraints used for pruning use signed 64-bit integers. In the supported range there are at most 256 sites, $B\le72$, every multiplier is at most $M=2^{24}$, and $|c_j|\le4M$. The largest absolute numerator before division is bounded by $2\cdot256\cdot72\cdot4M+2\cdot256M<2^{42}$, including both the terms already assigned and the unused-site bounds. Divisors are checked positive. Every assigned value fits in a 32-bit integer. Each unsigned 64-bit counter is checked before incrementing and the search aborts on overflow.
