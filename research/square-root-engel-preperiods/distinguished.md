# Necessary conditions for a distinguished terminal word

Use the notation of the [integer terminal-word test](terminal-words.md). Suppose an integer radicand $k=m^2+d$, $1\le d\le2m$, could be obtained by the distinguished ending of a nondecreasing word $w_0=m,\ldots,w_{n-1}$ of length $n\ge3$. The tail starts at index $n+1$. Write $k=s^2f$ with $f$ squarefree. Then:

* For even $n\ge4$, $D\mid\delta$ and
  $$\frac1m\le\sum_{i=2}^{n-2}\frac1{w_i+1},\qquad w_2+1\le(n-3)m.$$
  In particular **length four is impossible**. This rules out least preperiod equal to five on the distinguished branch, in addition to the previously proved length-three exclusion.
* For odd $n\ge3$, $B\mid s\delta$, $s\ge2$ and
  $$\frac1s\le\sum_{i=1}^{n-2}\frac1{w_i+1},\qquad w_1+1\le(n-2)s,\qquad f<(n-2)^2.$$
  Thus no squarefree integer radicand can arise in the distinguished branch at any odd length. For length five the only possible squarefree fields are $f=2,3,5,6,7$.

For the proof insert $t=2BD/\delta$ in the first terminal equation. It gives $kCD(BC+\delta)=AB(AD+\delta)$. For even $n$ the determinant $AD-BC$ is $\delta$, giving
$$A^2-kC^2=(\delta/D)^2.$$
The square of a rational number is an integer only when the rational number is an integer. For odd $n$ the determinant is $-\delta$ and instead
$$kC^2-A^2=k(\delta/B)^2.$$
Consequently $B^2\mid f(s\delta)^2$. Each prime valuation of $f$ is at most one, hence $B\mid s\delta$.

Write $A_j,C_j,\delta_j$ for the upper left, lower left, and unsigned determinant after the first $j$ digits. Both $U_j=A_j/\delta_j$ and $U_j=m C_j/\delta_j$ obey $U_{j+1}=U_j+U_{j-1}/w_j$ for $j\ge1$. The top sequence starts with $(U_0,U_1)=(1,1)$ and strictly increases from $U_1$ onwards. For the bottom sequence $(U_0,U_1,U_2)=(0,1,1)$ and the strict increases start at $U_2$. In either sequence, within its increasing range,
$$0<\frac{1}{U_j}-\frac{1}{U_{j+1}}\le\frac1{w_j+1},$$
because $1\le U_j$ and $U_{j+1}\le U_j(1+1/w_j)$.

In the even case $U_{n-1}=m D/\delta$ for the bottom sequence; it exceeds one and equals $m/h$ for the positive integer $h=\delta/D<m$. Thus $1-1/U_{n-1}\ge1/m$. In the odd case the top sequence gives $U_{n-1}=B/\delta=s/h$ with $h=s\delta/B$ a positive integer strictly below $s$. Telescoping from $U_2=1$ or $U_1=1$ proves the sum bounds. Monotonicity of the digits bounds each summand by the first. Finally $\sqrt{k}<m+1\le w_1+1\le(n-2)s$ in the odd case. The remaining higher lengths and sporadic divisors are unresolved.
