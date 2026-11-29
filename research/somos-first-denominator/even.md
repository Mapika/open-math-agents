# The even-order Somos numerator and a two-parity density

For the standard Somos recurrence with initial ones, let $N(k)$ denote the first nonintegral index, starting at zero. The following rule supplies exact first failure at $2k$ on an explicit set of **even** orders of lower natural density $5/128$ among all positive integers. Combined with the previously derived odd-order rule, the union has lower density $5/64$. In particular, for $d=5,6,7$ and $J\ge4$,
$$
N(2^{J+1}d)=2^{J+2}d.
$$
Hernandez Juan's first-block identities and computation through $8191$ are the starting point. The odd-order calculation and its notation are in the companion note. [Hanna](https://oeis.org/A030127) · [Hernandez Juan, §2.1](https://hexagonmath.org/pdf/2611.00597v1).

Write $k=2m$, with $m\ge16$ divisible by eight, $D=\gcd(m,16)$, and $Q$ the numerator of the update at $2k$. Let $d=4,5,6,7$ be the number given by the top three binary digits of $m$. Read the other digits from right to left. If they contain a one, let $b$ be one plus the number of zeros **after reading the first one** modulo two. Then $Q$ is congruent modulo $D$ to the entry in the indicated column.
 
| $d$ | $b=0$ | $b=1$ | omitted digits all zero |
|---|---:|---:|---:|
| 4 | 8 | 12 | 0 |
| 5 | 12 | 8 | 8 |
| 6 | 4 | 0 | 12 |
| 7 | 0 | 4 | 4 |

Whenever the residue is nonzero modulo $D$, the preceding full integer block and the denominator $a_k=m$ give $N(k)=2k$. For $m=d2^J$ in the displayed infinite families the last column applies and $D=16$.

To verify the rule, put $c_t=a_{k+t}-1$ and $A=m-1$. For $0\le t<k$ the divisor is one. Expanding gives $c_t=A+\sum_{u<t}c_u+h_t$, where $h_t=0$ for $t<m$, $c_t=A2^t$ there, and
$$
h_{m+s}=c_s+A\sum_{i=0}^{s}2^ic_{2s-i}\qquad (0\le s<m).
$$
The term $c_s$ records the additional linear occurrence in the central square. As in the odd case, the exact prefix-sum coefficients on $h_{t-a}$ are $1$ at $a=0$ and $2^{a-1}$ at $a\ge1$. Reducing modulo $D$, take $w=(1,1,2,4,8)$ and replace $A$ by $-1$ throughout. All numerical profile computations lift these identities to the surrogate with $A=-1$ modulo 16 and project back to $D$.

Set $f(j)=c_{2m-j}$ for $1\le j\le m$, zero at $j>m$. For $0\le s\le7$, all convolution factors indexed $2s-i$ are early, so $h_{m+s}\equiv (s+1)4^s-2^s$. Convolution with $w$ gives the new seed $V=(0,6,2,0,8)$, zero outside these five positions. The seam $j=m-s$ has $2j>m$. For $j\le m-8$, all terms $c_{s-a}$ in the extra linear summand vanish modulo $D$, since $s=m-j\ge8$ and $a\le4$. In each quadratic summand only $i\le3$ contributes. Hence one obtains exactly the same kernel as for odd orders,
$$
f(j)\equiv V(m-j)+\sum_{i=0}^{8}B_i f(2j+i),\qquad B=(15,14,11,6,10,4,4,8,8).
$$
Indeed its polynomial is $-\sum_a w_a X^{2a}(1+2X+4X^2+8X^3)$ modulo 16. Any argument greater than $m$ in the expanded expression is at most $2(m-8)+11=2m-5$, so the discarded original early term $c_{2m-(2j+i)}$ has index at least five and vanishes. For $j>m$ the extended equation is zero on both sides.

A finite profile $v$ centered at $M$ contributes $v(M-j)$; all arrays are extended by zero. The new contribution under the kernel is centered at $\lfloor M/2\rfloor$ and is
$$
(T_e v)(z)=\sum_i B_i v(2z+e-i),\qquad e=M\bmod2.
$$
The recursion expands into a sum over all positive centers $m,\lfloor m/2\rfloor,\ldots,1$, since $2j+i>j$ at every argument $j\ge1$. The first two bits are zeros and
$$
V\xrightarrow{0}(0,2,2,4,8)\xrightarrow{0} C=(0,10,2,12,8).
$$
A further zero fixes $C$. A one sends $C$ to $F=(6,14,4,8)$, state 3 of the odd-order four-profile table. From there, zero flips the parity of the state and one preserves it. Every profile used has sum zero modulo 16 and is supported at offsets zero through four.

At the center $j=m$ the term $c_m\equiv V(0)=0$. Thus the central product in $Q=\sum_{j=1}^{m}(1+c_j)(1+f(j))$ gives the same simplification as before, using $c_j=-2^j$ at $j<m$:
$$
Q\equiv-14+\sum_{j=1}^m f(j)-2 f(1)-4 f(2)-8 f(3)\pmod D .
$$
All centers at least eight make zero contribution to this expression. Starting with the profile $v$ at $d$, add the three profiles at centers $d,\lfloor d/2\rfloor,1$. For the unweighted term, a profile at $M$ contributes $\sum_{0\le z<M}v(z)$, which includes the necessary truncation of $C$ at $d=4$. The four regular profiles give the first two columns of the table, indexed by state parity. Starting with $C$ gives $0,8,12,4$ respectively. The accompanying program verifies these finite identities including the full support.

For density, fix one interval of a given binary length and first three digits, or an initial segment of such an interval. For any fixed valuation $t=v_2(m)\ge3$, pair classes with the bit in position $t+1$ switched and all other bits fixed. Provided $t+1$ is below the leading three digits, that bit is processed after the first one, so the two parity classes are balanced up to two endpoints for each $t$. Cases where that bit meets the leading digits account for $O(1)$ numbers per interval. The discrepancy after summing the valuations over a block of binary length $J$ is $O(J)$, and $O(J^2)$ over all smaller lengths. At $t=3$ exactly one of each pair succeeds for all $d$, because $D=8$. On $t\ge4$, both succeed for $d=4,5$ and one succeeds for $d=6,7$ because $D=16$. Since $t=3$ and $t\ge4$ each occupy density $1/16$ among all $m$, the rates for the two halves of a dyadic block are $3/32$ and $1/16$. The lower density in $m$ is $5/64$, attained at complete dyadic blocks, and becomes $5/128$ in $k=2m$. The odd-order family has the same two local rates and the same endpoints for its lower density; adding its count gives the claimed $5/64$ among all orders.

There is also a relation between neighboring even and odd orders. If $t=v_2(m)$ is odd and the binary digit in position $t$ is below the three leading digits, the odd-order state contributes parity $t$ after these first $t+1$ digits, while the even-order state contributes parity one. Their subsequent parities therefore coincide. The original numerators for $k=2m$ and $2m+1$ have equal residues modulo $D$ in these cases.
