# Row symmetry and its first correction for Boolean Frobenius blocks

Geoffrey Critzer's [A366141](https://oeis.org/A366141) counts labelled Boolean matrices whose block on every pair of strongly connected components is constant. Write $T(n,k)$ for the number with exactly $k$ all-one diagonal blocks, and $D_n$ for the number of labelled loopless acyclic digraphs on $n$ vertices. Critzer gives the bivariate generating function $D(x+y(e^x-1))$, where $D$ is the exponential generating function for the $D_n$. We prove his limiting symmetry conjecture uniformly over the whole row, and determine the sign and first term of the asymmetry. [Gregory, Kirkland and Pullman](https://doi.org/10.1016/0024-3795(93)90323-G) develop the Frobenius-block matrix theory used in the sequence's definition.

**Theorem.** Uniformly for $0\le k\le n$,
$$
T(n,k)=\binom nk D_n\bigl(1+O(n^2 2^{-n/2})\bigr).
$$
In particular $T(n,k)/T(n,n-k)$ tends uniformly to $1$. For $0<k<n/2$ the numerator is strictly larger, and uniformly in that range its excess, divided by $\binom nk$, is
$$
\frac{k(n-k)(n-2k)}6 D_{n-2}\bigl(1+O(n^6 2^{-(n-2)/2})\bigr).
$$
At $k=0$ or $2k=n$ the two counts are equal. For fixed $k\ge1$ this implies the sharper equivalent
$$
 \frac{T(n,k)}{T(n,n-k)}-1\sim \frac{4\rho^2 k}{3}\,4^{-n},
$$
where $\rho$ is the smallest positive zero of $\sum_{j\ge0}(-1)^j z^j/(j!2^{\binom j2})$.

**Counting by the component partition.** Fix a partition of the $n$ labelled vertices into $b=n-d$ nonempty blocks, of which $u$ have at least two vertices. The off-diagonal blocks encode an arbitrary loopless DAG on the $b$ blocks. Its lift puts an entire zero or an entire one at each block pair. A nonsingleton diagonal block must be all-one: a path between vertices in one component stays in that component, so an all-zero internal adjacency cannot make two distinct vertices mutually reachable. A singleton block carries either diagonal value. Conversely these choices produce exactly the specified components, since any cycle visiting two blocks would give one on the quotient. Hence the partition contributes
$$
D_{n-d}\binom{n-d-u}{k-u},
$$
using zero for binomial coefficients with an out-of-range lower argument. This is also Critzer's generating-function decomposition.

For $k\le n/2$ the corresponding binomial coefficient for $n-k$ is $\binom{n-d-u}{k-d}$. We have $d\ge u$ and $2k-d-u\le n-d-u$. Binomial symmetry and increase to the midpoint therefore give the claimed weak inequality for each partition, including vanishing cases. At $d=0$ the contribution is exactly $\binom nk D_n$, independent of reflection. At $d=1$ a single doubleton gives the symmetric term $\binom n2\binom{n-2}{k-1}D_{n-1}$. At $d=2$ two doubletons also give a symmetric contribution ($u=d$); a single triple contributes to the difference
$$
\binom n3\left(\binom{n-3}{k-1}-\binom{n-3}{k-2}\right)D_{n-2}
=\binom nk\frac{k(n-k)(n-2k)}6 D_{n-2}.
$$
This proves strictness for all $0<k<n/2$, even the first instance $n=3,k=1$. At $k=0,n$ only the singleton partition contributes.

**Bounds on the tails.** There are at most $n^{2d}$ partitions with $n-d$ blocks: join every nonleast vertex of each block to its least vertex and encode these $d$ edges in sorted order. Each binomial multiplicity is at most $\binom nk$; to see this, map each choice of $k$ marked blocks to their $k$ least vertices. There are at least $2^{m-1}D_{m-1}$ DAGs on $m$ vertices: adjoin the last labelled vertex as a sink with any subset of the first $m-1$ vertices as incoming neighbors. Iteration gives $D_{m-h}/D_m\le2^{-h(2m-h-1)/2}\le2^{-hm/2}$ for $0\le h\le m-1$. The $d\ge1$ terms divided by $\binom nk D_n$ are thus bounded in total by the geometric series with terms $(n^2 2^{-n/2})^d$. This proves the uniform estimate.

For the difference the terms with $d\ge3$, divided by $\binom nk D_{n-2}$, are bounded in total by $n^4\sum_{h\ge1}(n^2 2^{-(n-2)/2})^h$, on setting $h=d-2$. The positive coefficient $k(n-k)(n-2k)/6$ is at least $1/6$ in the indicated range, so the same absolute error is also a uniform relative error up to a fixed factor. Finally the classical enumeration of labelled DAGs gives $D_n\sim C n!2^{\binom n2}\rho^{-n}$ for a positive constant $C$. Taking the quotient at $n-2,n$ and using the uniform estimates yields the displayed fixed-$k$ equivalent. Only this last equivalent uses the classical DAG asymptotic. [McKay, Oggier, Royle, Sloane, Wanless and Wilf, eqs. (2)–(4)](https://cs.uwaterloo.ca/journals/JIS/VOL7/Sloane/sloane15.pdf).
