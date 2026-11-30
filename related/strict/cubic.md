# A uniform cubic for the strict decreasing-ratio recurrence

For integers $a,b\ge1$ start at $u_0=a,u_1=ab$ and take $u_{n+2}$ to be the greatest integer strictly below $u_{n+1}^2/u_n$, for as long as the denominator is positive. The series
$$G=(a-x^2)/(1-bx+(b/a)x^3)$$
gives the entire sequence if and only if $a\ge2$ and $a\mid b$. In those cases the least rational homogeneous recurrence order, including arbitrary onset, is three. The instances $(a,b)=(2,8),(2,16)$ were conjectured by Colin Barker. Hasler records the $(4,4)$ example as the original strict variant of an alternating sequence. The accepted fixed-parameter Lean proofs for [A022027](https://github.com/lefttosolve2/open-math-agents/pull/17728) and [A022028](https://github.com/lefttosolve2/open-math-agents/pull/17122) are prior results. [A022027](https://oeis.org/A022027) · [A022028](https://oeis.org/A022028) · [A022030](https://oeis.org/A022030)

Write $m=b/a$ and $c_n=[x^n]G$. Then $c_0=a,c_1=ab,c_2=ab^2-1$ and $c_{n+3}=bc_{n+2}-mc_n$. Put $h_n=c_{n+1}^2-c_nc_{n+2}$. Direct substitution gives
$$ h_0=a,\quad h_1=1,\quad h_2=b^2,\qquad h_{n+3}=bm h_{n+1}+m^2 h_n.$$
For the last identity substitute $c_{n+3},c_{n+4},c_{n+5}$ using the cubic and expand. Thus every $h_n$ is positive. For integral $c_n>0$ the strict update is equivalent to $0<h_n\le c_n$, including equality at the upper endpoint.

Suppose $a\ge2$, $m$ is integral and $b\ge3$. Then $1\le m\le b/2$. Let $r=5b/6$. The initial successive ratios are $b$ and $b-1/(ab)$, both at least $r$. If two successive ratios are at least $r$, the next is at least $b-m/r^2\ge r$, since $r^2\ge 3$ and $m\le b/2$. This proves positivity and the ratio bound for every $c_n$. Also
$$bm + m^2/r\le b^2(1/2+1/10)<r^2,$$
since $r\ge 5/2$. Hence $c_{n+3}\ge r^2c_{n+1}\ge bm c_{n+1}+m^2c_n$. In the initial three slots $h_n\le c_n$, since $b^2\le ab^2-1$. The positive recurrence for $h$ propagates this upper bound. When $a=b=2$, the cubic gives $c_{n+2}=c_{n+1}+c_n+1$ by induction from $n=0$, so $c_{n+3}=2c_{n+1}+c_n+2$. The same comparison proves every strict update. In every sufficiency case the cubic is integral and induction identifies $u=c$.

If $a$ does not divide $b$, the coefficient $c_5=ab^5-4b^3+b/a$ is nonintegral. For $(a,b)=(1,1)$ the denominator of the strict update reaches zero, so it gives no infinite orbit. If $a=1,b\ge2$, the candidate already gives $h_2=b^2>c_2=b^2-1$; the first two updates agree and the third fails. Finally $D=1-mx(a-x^2)$ is coprime to the numerator and has degree three. Its degree gives a recurrence from the first length-three window since the numerator has smaller degree. Multiplication by any eventual recurrence polynomial makes $G$ a polynomial, so that polynomial must be divisible by $D$.
