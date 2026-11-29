# Two arithmetic progressions of Somos orders

Let $N(k)$ be the first noninteger index of the standard Somos-$k$ sequence with $a_0=\cdots=a_{k-1}=1$. For every $k\ge8$ in the following progressions, Hanna's two-position conjecture holds:
$$
\begin{array}{c|c}
k\equiv0\pmod{12} & N(k)=2k,\\
k\equiv5\pmod6 & N(k)\in\{2k,2k+1\}.
\end{array}
$$
Their union has natural density $1/4$. The first numerator modulo three in the first progression is constant; the second numerator in the second progression, when it is reached, depends only on the parity of the binary digit sum of $\lfloor k/2\rfloor$. We use Hernandez Juan's first-block recurrence. His later elimination established a general upper bound, and his computation tested the two positions through 8191. [Hanna](https://oeis.org/A030127) · [Delayed orders](https://oeis.org/A101591) · [Hernandez Juan, §2.1](https://hexagonmath.org/pdf/2611.00597v1).

## An endpoint identity

Write $k=2m+e$ with $e\in\{0,1\}$, $A=m-1$, $\delta=1-e$, $b_t=a_{k+t}$ and $c_t=b_t-1$ for $0\le t<k$. This whole block consists of integers since the dividing entries are the initial ones. Expanding the defining products gives
$$
c_t=A+\sum_{u<t}c_u+h_t,\qquad
h_t=0\ (t<m+e),\qquad
h_{m+e+s}=\delta c_s+A\sum_{i=0}^s 2^ic_{2s+e-i}\ (0\le s<m).
$$
In particular $c_t=A2^t$ for $t<m+e$. In the even case $c_m=A2^m+mA$, so $c_m\equiv A2^m\pmod m$. Let $Q=\sum_{j=1}^m b_jb_{k-j}$ be the numerator at $2k$, with divisor $m$. For odd $k$ the following identity is exact; for even $k$ the equality is modulo $m$:
$$
Q = m-2A+2m c_{k-1}+3h_{k-1}
       +\delta(c_m-4c_{m-1})-A^2 2^k.
$$
Indeed the linear terms in $Q$ are $\sum_{u<k}c_u-c_0+\delta c_m$. In the quadratic terms replace $c_j$ by $A2^j$, exactly for odd $k$ and modulo $m$ for even $k$. The term $j=1$ gives $2A c_{k-1}$, and the remaining shifted sum is
$$
4(h_{k-1}-\delta c_{m-1})-A2^{m+1}c_{m+e-1}.
$$
Now $c_{m+e-1}=A2^{m+e-1}$ and $\sum_{u<k}c_u=2c_{k-1}-A-h_{k-1}$. Substitution proves the identity. This is also the endpoint form of Juan's (2.6) and (2.9).

If $3\mid m$, reduction shows that $Q\equiv 2+\delta 2^m-2^k\pmod3$. For $12\mid k$, $m$ is even and divisible by three, so $Q\equiv2\pmod3$ and $a_{2k}=Q/m$ is nonintegral.

## Odd order and the second division

Suppose now $k=2m+1\equiv5\pmod6$, so $m\equiv2\pmod3$ and $m\ge5$. In this section all equalities are in $\mathbb F_3$, except for subscripts and ordinary binary digits. Thus $A=1$ and $2=-1$. The exact endpoint identity gives $Q=1+c_{k-1}=b_{k-1}$. If $a_{2k}$ is integral, its residue is $2Q$. At the next update the divisor is $b_1=2m-1$, a multiple of three. The numerator is
$$
b_2a_{2k}+\sum_{i=1}^{m-1} b_{i+2}b_{k-i}.
$$
Write $t=(-1)^m$. The geometric early terms give $b_i=1+(-1)^i$ for $i\le m$, while $b_{m+1}=-t$, $b_{m+2}=1+t$. The latter two follow from $h_{m+1}=2$, $h_{m+2}=16$. Thus $b_{i+2}=b_i$ for $i\le m-2$ and $b_{m+1}=b_{m-1}-1$. The numerator consequently equals
$$
2Q-b_m b_{m+1}-b_{m+2}=2Q,
$$
because $(1+t)(1-t)=0$. It remains to show $b_{k-1}\ne0$.

Put $w(j)=b_{k-j}$ for $1\le j\le k$. For $m<j\le k$ it equals $w_0(j)=1-(-1)^j$; extend $w$ by $w_0$ for $j>k$. For $t'=m+1+s$ the first-block equation gives $c_{t'}+c_{t'-1}=h_{t'}-h_{t'-1}$. Subtracting adjacent convolutions gives
$$
h_{t'}-h_{t'-1}=c_{2s+1}-c_{2s}+1 .
$$
Indeed before reduction the convolution sum $H_s=\sum_{i=0}^{s}2^ic_{2s+1-i}$ has $H_s-4H_{s-1}=c_{2s+1}+2c_{2s}-2^{s+1}c_s$ for $s\ge1$. Here $c_s=(-1)^s$, $4=1$, and $A=1$. At $s=0$ the displayed identity is $2=c_1-c_0+1$ and holds as well. Reversing indices gives
$$
w(j)+w(j+1)=w(2j)-w(2j+1)\qquad(1\le j\le m).
$$

Let $v(j)=w(j)-w_0(j)$, supported on $1\le j\le m$. The baseline gives $w_0(j)+w_0(j+1)=2$ and $w_0(2j)-w_0(2j+1)=1$. Solving $v(j)+v(j+1)=v(2j)-v(2j+1)-1$ backward from $m$ therefore gives
$$
v(j)=[x^{m-j}]V(x)+\sum_{s\ge0} [x^s]B(x)\, v(2j+s),
\qquad V(x)=\frac{-1}{1-x^2},\quad B(x)=\frac{1-x}{1+x^2}.
$$
Here and below a coefficient of negative degree is zero, so the equation also holds for $j>m$. The factors express an alternating sum over successive $j$; each $v(2j+2r)-v(2j+2r+1)$ is weighted by $(-1)^r$. Iteration terminates because every new argument is at least twice the preceding one. At depth $l$ the contribution to $v(1)$ is the coefficient of $x^{m-2^l}$ in
$$
V(x)\prod_{i=0}^{l-1} B(x^{2^i})
=-\frac{\prod_{i=0}^{l-1}(1-x^{2^i})}{1-x^{2^{l+1}}}.
$$
The product telescopes since $\prod_{i=0}^{l-1}(1+x^{2^{i+1}})=(1-x^{2^{l+1}})/(1-x^2)$. In the numerator the coefficient at $r<2^l$ is $(-1)^{s_2(r)}$ by uniqueness of binary expansion, where $s_2$ counts ones. At $m-2^l$ the coefficient vanishes unless bit $l$ of $m$ equals one. When it equals one, the contribution is $-(-1)^{s_2(m\bmod 2^l)}$. Reading the set bits from the least significant end, their contributions alternate $-1,+1,-1,\ldots$. Therefore
$$
w(1)=\begin{cases}2 & s_2(m)\text{ even},\\1 & s_2(m)\text{ odd}.\end{cases}
$$
In particular $Q=w(1)\ne0$ in $\mathbb F_3$. If the first candidate was integral, the second numerator $2Q$ is nonzero modulo three and the denominator is divisible by three, proving the assertion.
