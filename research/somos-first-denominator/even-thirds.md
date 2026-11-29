# A binary criterion for the second Somos numerator in even order

For each $k\ge8$, let $m=\lfloor k/2\rfloor$, and consider the first two possible noninteger updates $a_{2k}$ and $a_{2k+1}$. Write $h(s)=s_2(s)\bmod2\in\{0,1\}$. For every even order $k=2m$ with $m\equiv2\pmod3$, the divisor at the second update is $2m-1$, a multiple of three. If $a_{2k}$ is integral, the residue of the second numerator modulo three is as follows, with $s=\lfloor m/4\rfloor$.

| $m\bmod4$ | Second numerator mod 3 |
|---|---|
| 0 | $1+h(s)-h(s-1)$ |
| 1 | $-h(s)$ |
| 2 | $2-2h(s)$ |
| 3 | $1$ |

In particular every order $k\equiv22\pmod{24}$ satisfies Hanna's conjecture. Combining all nonzero table entries with the two disjoint progressions in the companion paper proves the conjectured two-position assertion on an explicit set of orders of natural density $13/36$. The computation uses Hernandez Juan's first-block recurrence (2.2)–(2.5). [A030127](https://oeis.org/A030127) · [A101591](https://oeis.org/A101591) · [Hernandez Juan](https://hexagonmath.org/pdf/2611.00597v1).

## The central terms and reversed recurrence

Use $b_j=a_{k+j}$, $c_j=b_j-1$, $A=m-1$ and the first-block correction $h_t$ with subscript as in the companion note. All equalities about their values in this proof are modulo three. Since $m\equiv2$, $A=1$. Write $z=(-1)^m$. For $j<m$, $b_j=1+(-1)^j$. The three subsequent values are
$$
b_m=z,\qquad b_{m+1}=1-z,\qquad b_{m+2}=1+z,
$$
as the successive central corrections $h_m,h_{m+1},h_{m+2}$ are $2,1,1$ modulo three and $m\ge5$. The identity for the first numerator $Q$ in the companion note becomes exact in even order on restoring the single omitted correction $m A c_m$ when the factor $c_m$ is replaced by $A2^m$ in the quadratic sum. Thus
$$
Q=c_{k-1}+z-1 .
$$
Indeed $1+mA=0$, $c_{m-1}=-z$ and $2^k=1$. If $a_{2k}$ is integral it has residue $2Q$, so the next numerator is
$$
b_2 a_{2k}+\sum_{i=1}^{m-1} b_{i+2} b_{k-i}
=2Q-b_m^2-b_{m+2}=2 b_{k-1}+z .
$$
For the first equality, $b_{i+2}=b_i$ throughout the sum except at $i=m-2$ where $b_m=b_{m-2}-1$. The notation $h(s)$ for binary parity is independent of $h_t$.

Put $w(j)=b_{k-j}$ and take the early baseline $w_0(j)=1+(-1)^j$. The deviation $v=w-w_0$ is zero for $j>m$, extending beyond the original block by this same convention. Write $j=m-u$. For $1\le u<m$, the difference of two successive quadratic convolutions gives
$$
h_{m+u}-h_{m+u-1}=c_{2u}-c_{2u-1}-1-(-1)^u.
$$
Here the geometric correction in the convolution difference is $-2^{u+1}c_{u-1}=-1$, and the extra linear term changes by $c_u-c_{u-1}=-(-1)^u$. Since $c_{m+u}+c_{m+u-1}=h_{m+u}-h_{m+u-1}$, subtracting the baseline yields
$$
v(j)+v(j+1)=v(2j)-v(2j+1)+1-(-1)^u.
$$
At $u=0$, the left side instead equals $v(m)=2$. Solving backward from $m$ gives the same substitution kernel $B(x)=(1-x)/(1+x^2)$ as in the odd case. Its seed is now
$$
V(x)=\frac{2+(1-x)^{-1}-(1+x)^{-1}}{1+x},
\qquad (1-x^2)V(x)=2-\frac{2x^2}{1+x}.
$$
The constant 2 accounts for the altered seam.

## Coefficients and density

For any such seed, iteration of the reversed recurrence gives the following coefficient expression:
$$
v(1)=[x^m]\,(1-x^2)V(x)
\sum_{l\ge0} x^{2^l}\frac{\prod_{i<l}(1-x^{2^i})}{1-x^{2^{l+1}}}.
$$
Indeed each level $l$ contributes $[x^{m-2^l}]V(x)\prod_{i<l} B(x^{2^i})$, exactly as in the companion note. The coefficient of $x^m$ in the sum is $h(m)$: the successive set bits of $m$ contribute $+1,-1,+1,\ldots$. Since $w_0(1)=0$, the second numerator equals $2v(1)+z$, hence is
$$
h(m)-\sum_{i=0}^{m-2}(-1)^{m-2-i}h(i)+(-1)^m.
$$
To evaluate the alternating sum, put $T_i=(-1)^{h(i)}$ and $P(q)=\sum_{0\le i<q}T_i$. Then $h(2j)=h(j)$, $h(2j+1)=1-h(j)$, $P(2j)=0$, and $P(2j+1)=T_j$. Pairing consecutive terms shows the displayed residue is $1+h(r)-h(r-1)+P(r-1)$ if $m=2r$, and $-h(r)-P(r)$ if $m=2r+1$. The four cases of $r$ parity give precisely the table.

For each residue $m=4s+j$ the condition $m\equiv2\pmod3$ selects one residue class of $s$ modulo three. In each such class $h(s)$ is half zero and half one in natural density. To see this, write $T_s=(-1)^{s_2(s)}$, and use the three cube roots of unity $\omega$ to isolate $s\bmod3$. On an aligned block $u2^d\le s<(u+1)2^d$ the signed character sum is $T_u\omega^{u2^d}\prod_{a<d}(1-\omega^{2^a})$. It vanishes for $\omega=1,d>0$ and has magnitude $3^{d/2}$ for either primitive root. Any initial interval splits into at most one aligned block of each size, giving error $O(X^{\log_2\sqrt3})=o(X)$. The same balance holds for $h(s-1)$ among positive $s$ in a class.

For the first row of the table, the additional joint probability of $h(s)=0,h(s-1)=1$ is $1/3$ in each class. Indeed $T_sT_{s-1}=(-1)^{1+v_2(s)}$. By the Chinese remainder theorem every valuation $v_2(s)=e$ occurs in the class with relative frequency $2^{-e-1}$, and the tail $v_2(s)\ge E$ has relative frequency $2^{-E}$. The limiting mean of the product is therefore $-1/3$. Expanding $(1+T_s)(1-T_{s-1})/4$ and using the two zero means gives $1/3$. The conditional fraction of nonzero table entries is consequently
$$
\frac{(2/3)+(1/2)+(1/2)+1}{4}=\frac23.
$$
The orders $k=2m$ with $m\equiv2\pmod3$ have density $1/6$, contributing $1/9$. They are disjoint from the earlier proven $k\equiv0\pmod{12}$ and $k\equiv5\pmod6$, whose densities are $1/12$ and $1/6$. Their union has density $13/36$. Vanishing entries of the table impose no conclusion about the actual integrality of either term.
