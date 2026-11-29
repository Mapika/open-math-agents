# A coefficient proof of the recurrence for exactly two successions

For a permutation of $1,\ldots,n$, a succession is an adjacent pair of entries differing by one in absolute value. Write $a_n$ for the number with exactly two successions. We prove R. J. Mathar's six-step recurrence as stated at A086853. Kotěšovec subsequently listed a fourth-order recurrence at both A086853 and A000349, the latter counting $a_n/2$. Riordan's work on rising and falling successions predates both. The six-step recurrence already follows algebraically from the fourth-order one. Here is a self-contained derivation from the marked edges of a permutation. [A086853](https://oeis.org/A086853) · [A000349](https://oeis.org/A000349) · [Riordan](https://doi.org/10.1214/aoms/1177700181)

Let $S_n(t)=\sum_\pi t^{s(\pi)}$, where $s(\pi)$ is the number of successions, and include the empty permutation at $n=0$. Mark an arbitrary subset of the successions and give each mark weight $u=t-1$. For a given permutation, summing over markings gives $(1+u)^{s(\pi)}$.

Each marked edge joins two consecutive **values**. The marked components are intervals of consecutive values, with singleton intervals included. The path of permutation positions must traverse each nonsingleton interval consecutively, in increasing or decreasing order. Conversely, given the interval lengths in increasing value order, an arbitrary order of all the intervals and an independent orientation of each nonsingleton interval specify a unique marked permutation. Adjacent blocks may incidentally form another succession across their boundary. That edge is unmarked, so it causes no ambiguity in the inverse.

A singleton block has weight $x$ and a block of length $j\ge2$ has weight $2x^j u^{j-1}$. If the number of blocks is $m$, their order contributes $m!$. Thus
$$
 H(x,t):=\sum_{n\ge0}S_n(t)x^n=F\biggl(x\frac{1+(t-1)x}{1-(t-1)x}\biggr),
 \qquad F(z)=\sum_{m\ge0}m!z^m.
$$
This is an identity of formal power series in $x$ with polynomial coefficients in $t$. Coefficient comparison gives $z^2F'(z)=(1-z)F(z)-1$.

Set $y=x(1-x)/(1+x)$ and $A(x)=[t^2]H(x,t)=\sum a_n x^n$. To compute this coefficient, expand the argument of $F$ as $y+bt+dt^2+O(t^3)$, where $b=2x^2/(1+x)^2$ and $d=2x^3/(1+x)^3$. Substitution into $A=dF'(y)+(b^2/2)F''(y)$ and use of the differential equation give
$$
 A(x)=\frac{2\{-(x^3+x^2-x+1)+(x^4-x^3+3x^2-2x+1)F(y)\}}{(1-x)^4(1+x)}.
$$

Let $\theta=x\,d/dx$. In the order $j=0,\ldots,6$, Mathar's coefficient polynomials $P_j(v)$ are
$$
\begin{gathered}
2465-514v,\quad 2(257v^2-955v-1085),\quad -555v^2+2483v-1670,\\
16(-17v^2+73v-75),\quad 354v^2+528v-2299,\\
2(-121v^2+1045v-1401),\quad 3(67v-115)(v-4).
\end{gathered}
$$
The exact differential identity is
$$
 \sum_{j=0}^6 x^j P_j(\theta+j)A(x)=1846x^3+918x^4.
$$
It only requires rational function arithmetic. Represent $C(x)+E(x)F(y)$ by the pair $(C,E)$. Differentiate it by
$$
 (C,E)\longmapsto
 \left(C'-\frac{Ey'}{y^2},\ E'+\frac{Ey'(1-y)}{y^2}\right).
$$
Multiply by $x$ to apply $\theta$. Apply this rule twice to the displayed pair for $A$, substitute in the seven polynomials and collect terms. The resulting pair is $(1846x^3+918x^4,0)$. The accompanying [short exact checker](check.py) reproduces every symbolic calculation over the rationals. The intermediate divisions are legitimate in the formal Laurent-series field.

Finally $[x^n]x^jP_j(\theta+j)A(x)=P_j(n)a_{n-j}$ for $j\le n$. Taking any coefficient with $n\ge6$ proves the full recurrence in the [registered statement](https://github.com/lefttosolve2/open-math-agents/pull/52197).
