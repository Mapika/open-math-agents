# A second attaining family and an exact finite check

Use Harrary’s notation $h$ for the omitted successor map, so all loops are also omitted. Write $n\ge3$ and $m=n-1$. Suppose $v$ has $n-2$ incoming omitted arcs. Precisely one other vertex $u$ permits the edge to $v$; put $x=h(u)$, $y=h(v)$, and $R=[n]\setminus\{v\}$. Here $x\in R\setminus\{u\}$, and $y\in R$.

**One exceptional row.** Put $C_m=A000435(m)$, the connected fixed-point-free endofunction count. Then
$$
N(h)=(n-2)C_m-[y\ne u]\left(\frac{C_m}{m-1}-m^{m-2}\right).
$$
In particular a triangle in the omitted map, with all other vertices pointing to a single common vertex of the triangle, attains the conjectured maximum for every $n\ge3$, just as Howroyd's two-cycle construction does. This equality does not require the global conjecture.

Indeed all rows of $R\setminus\{u\}$ may choose every other vertex in $R$, and never enter $v$. In the one-sided construction where $u$ also omits $v$, the count is $(n-2)C_m$. The changed row replaces its option $x$ with $v$. When this option is used, $v$ redirects it to $w\in R\setminus\{y\}$. Contracting $v\to w$ preserves the component count even when $w=u$. If $J_z$ is the number of connected completions on $R$ with $u\to z$ and every other row fixed-point-free but otherwise unrestricted, the change is
$$
\sum_{w\ne y}J_w-(m-1)J_x .
$$
By relabeling all $J_z$ with $z\ne u$ equal $C_m/(m-1)$. For $z=u$, connectivity forces a rooted labeled tree directed to $u$, so $J_u=m^{m-2}$. This proves the formula.

**Exhaustive finite consequence.** The compression theorem reduces every maximum to a multiset of oriented cycles, with a count of directly attached leaves at every cycle vertex. Cyclic rotations give the same type, and the two-cycle need only have positive leaf count at one of the two vertices. The accompanying C++ program enumerates every such multiset once, by giving each cycle its lexicographically smallest cyclic rotation and using nondecreasing cycle types. Reflections are identified only if they are rotations of the same list. For each resulting omitted map, compute on vertex sets $S$
$$
A(S)=\prod_{i\in S}\bigl(|S|-1-[h(i)\in S]\bigr),
\qquad C(S)=A(S)-\sum_{\varnothing\ne U\subseteq S\setminus\{\min S\}} A(U)C(S\setminus U).
$$
The first product counts all maps preserving $S$. In the sum $S\setminus U$ is the proper component of its least vertex. Each disconnected map contributes exactly once. Set $A(\varnothing)=1$; the full-set value of $C$ counts the connected maps. The table records the number of reduced types, number attaining the maximum among those types, then the maximum. The independently known lower construction agrees in every row.

| n | reduced types | maximizing types | maximum |
|--:|--:|--:|--:|
|3|2|2|1|
|4|4|2|16|
|5|7|2|234|
|6|17|2|3776|
|7|29|2|69000|
|8|64|2|1424592|
|9|123|2|32957008|
|10|252|2|846579456|
|11|492|2|23941941120|
|12|1010|2|739831850000|
|13|1981|2|24814109700864|
|14|4007|2|898098661427904|

All signed 128-bit counts in the allowed range n≤18 are bounded by 17^18, below 2^74: every product counts a disjoint class of at most that many maps and the recurrence subtracts disjoint classes. All mask shifts in this range are below the 31-bit signed limit. Results reported here stop at n=14. [Harrary and Howroyd](https://oeis.org/A359628) · [Source registration](https://github.com/lefttosolve2/open-math-agents/pull/59829)
