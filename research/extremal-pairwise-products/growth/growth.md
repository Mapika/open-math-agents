# Schoenfield’s proposed universality fails at every size from eight onwards

There is a nested family of strict product orders, one for each $n\ge8$, whose least possible largest integer $B(n)$ exceeds the prescribed maximum $a(n)$ of OEIS A259762. It satisfies
$$
B(n)\sim134e\,2^{n-8},\qquad
\frac{B(n)}{a(n)}\longrightarrow\frac{67}{64}.
$$
Together with Schoenfield’s reported verification through six points and the seven-point certificate, this determines exactly which sizes satisfy his conjecture. [Schoenfield’s conjecture](https://oeis.org/A259762) · [verification through six](https://oeis.org/A237749) · [seven-point proof](https://github.com/Mapika/open-math-agents/blob/4902b458d11546a17e142922e1b46bbba6f8489c/research/extremal-pairwise-products/seven.md) · [registered eight-point disproof](https://github.com/lefttosolve2/open-math-agents/pull/95404).

**The family.** Start with the product order of $(318,186,148,127,122,118,115,109)$. Repeatedly prepend an entry $w$ satisfying $wh>v^2$, where $h$ is the bottom and $v$ the previous top. All new products then exceed all old products, and their relative order is fixed by the decreasing tuple. This defines one strict realizable order at every size. Conversely any realization satisfies this inequality at every added coordinate. For a fixed bottom the least next integer equals $J_h(v)=\lfloor v^2/h\rfloor+1$.

**The initial spread.** Every realization of the eight-point order has top minus bottom at least 133. To see this, denote the decreasing entries by $a,b,c,d,e,f,g,h$ and write $A=a-h,\ldots,G=g-h$. Six of the comparisons have a square strictly below a product:
$$
f^2<eg,\quad c^2<bf,\quad e^2<df,\quad d^2<ch,\quad b^2<ah,\quad g^2<eh .
$$
For positive integers $s^2<uv$ implies $2s+1\le u+v$ by AM–GM. Subtracting the common bottom gives
$$
 E\ge\max(2F-G,2G)+1\ge4F/3+1,\quad
 D\ge2E-F+1,\quad C\ge2D+1,\quad B\ge2C-F+1,\quad A\ge2B+1.
$$
In particular $D\ge5F/3+3$ and $A\ge34F/3+31$. If $A\le132$, then $F\le8$ and $D>2F$. The seventh comparison $dh<f^2$ implies $h(D-2F)<F^2$, whence $h<64$ and $a<196$. This contradicts the established minimum top 318 for this order. The argument bounds every possible positive bottom. [Eight-point exclusion, including all tops below 318](https://github.com/lefttosolve2/open-math-agents/pull/95404).

The spread 133 is attained for every sufficiently large bottom. Take the decreasing offsets
$$
(133,66,37,18,13,9,6,0).
$$
For large $h$ the products $(h+u)(h+v)$ are ordered by the pair $(u+v,uv)$ lexicographically. The 36 such pairs are distinct and have precisely the same order as the products of the original eight-tuple. This check includes tied offset sums; it is reproduced by the accompanying integer verifier.

**Uniform growth and the limiting constant.** Put $k=n-8$, $q=2^k$. In any realization let $v_j$ be the top after $j$ prepended entries, and set $d_j=v_j-h$. The integer update gives $d_{j+1}\ge2d_j+1$, so $d_t\ge134\cdot2^t-1$. Further, $v_{j+1}\ge v_j^2/h$. For fixed $0\le t<k$, with $r=2^{k-t}$ and $c=134\cdot2^t-1$, these inequalities give
$$
 B(n)\ge\min_{h>0} h(1+c/h)^r
 =cr\left(1+\frac1{r-1}\right)^{r-1}.
$$
The minimum here is over positive reals and occurs at $h=c(r-1)$ by differentiation. Hence $\liminf B(n)/q\ge e(134-2^{-t})$ for every fixed $t$; letting $t$ grow gives $134e$.

For the upper bound choose the integer bottom $h=134q$ and the offset tuple above for large $k$. With the least possible prepended top at each stage, $J_h(v)+1\le(v+1)^2/h$ for $v\ge h$. Therefore
$$
B(n)+1\le h(1+134/h)^q=134q(1+1/q)^q .
$$
This gives the matching upper limit. For the source sequence, the fixed-bottom recurrence starting at $v=h$ gives $a(n)\sim e\,2^{n-1}$. Its upper estimate $a(n)<e\,2^{n-1}$ follows immediately by putting $h=2^{n-1}$ in the same inequality. These facts give the stated limiting ratio. [Proof of the source sequence’s asymptotic](https://github.com/Mapika/open-math-agents/blob/4902b458d11546a17e142922e1b46bbba6f8489c/research/extremal-pairwise-products/limit.md).

**Every size.** If $k\ge4$, the lower estimate at $t=0$, monotonicity of $(1+1/m)^m$, and $q\ge16$ yield
$$
 B(n)/q\ge133(16/15)^{15}>128\,(68/25)>128e>a(n)/q.
$$
The middle comparisons use exact rational arithmetic and $e<68/25$, obtainable by summing its series through $1/5!$ and bounding the tail by $7/(6\cdot6!)$.

For $k=0,1,2,3$, Schoenfield’s recurrence evaluated at the respective bottoms $114,243,482,997$ gives upper bounds $307,636,1312,2659$ for $a(n)$. For each such cap $M$ enumerate $1\le h\le M$. The growth inequality for $d_j$ implies that a realization beneath the cap must have $A\le\lfloor(M-h+1)/q\rfloor-1$. The bound $34F/3+31\le A$ then restricts $F$ to a short interval. For each $1\le G<F$ set $g=h+G$, $f=h+F$. The least allowed next coordinates are bounded below successively by
$$
e_0=1+\max(\lfloor g^2/h\rfloor,\lfloor f^2/g\rfloor),\quad
d_0=1+\lfloor e_0^2/f\rfloor,\quad
c_0=1+\lfloor d_0^2/h\rfloor,\quad
b_0=1+\lfloor c_0^2/f\rfloor,\quad
a_0=1+\lfloor b_0^2/h\rfloor.
$$
Discard the triple if $d_0h\ge f^2$. Every remaining triple has $J_h^{\,k}(a_0)>M$. Run `python3 check_growth.py` to reproduce this finite calculation. This proves failure in all four remaining sizes.
