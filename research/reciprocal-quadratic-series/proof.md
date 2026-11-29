# Almost all reciprocal quadratic series in MSE 1264972

For positive integers $a,b$ write
$$
S(a,b)=\sum_{n=0}^\infty\frac{1}{n^2+2an+b},\qquad d=a^2-b.
$$
For every positive nonsquare $d$, the arithmetic nature of $S(a,a^2-d)$ is independent of the admissible shift $a>\sqrt d$, since changing the lower summation endpoint after completing the square changes the value by a rational number. Let $E$ consist of the positive nonsquare $d$ for which this series is algebraic.

**Theorem.** Distinct members of $E$ have distinct squareclasses in $\mathbb Q_{>0}^\times/(\mathbb Q_{>0}^\times)^2$. The product of any three distinct members of $E$ is nonsquare, as is the product of any four distinct members. In particular, with $\pi(X)$ the prime-counting function,
$$
|E\cap[1,X]|\le \pi(X)+O(X^{3/4}).
$$
Consequently the rationality equivalence in the question holds for all but $O(X^2/\log X)$ of the ordered pairs $1\le a,b\le X$. Individual positive nonsquares such as $d=2$ remain undecided. [Original question](https://math.stackexchange.com/q/1264972) · [Registered statement](https://github.com/lefttosolve2/open-math-agents/pull/14905)

## One squareclass

Euler's cotangent partial fractions give, for $t=\sqrt d\notin\mathbb Z$,
$$
\sum_{j\ge1}\frac1{j^2-t^2}=\frac1{2t^2}-\frac{\pi}{2t}\cot(\pi t).
$$
Because the shifted initial terms are rational, $d\in E$ precisely when $\pi\cot(\pi\sqrt d)$ is algebraic.

Write $d=m^2D$ with $D>1$ squarefree. The number $z=\exp(2\pi i\sqrt D)=(-1)^{2\sqrt D}$, using the logarithm $i\pi$, is transcendental by Gelʹfond–Schneider. Write $f_m(Z)=(Z^m+1)/(Z^m-1)$, so $\cot(\pi m\sqrt D)=i f_m(z)$. For distinct $m>k\ge1$, $f_m/f_k$ is nonconstant. At a primitive $m$-th root of unity $f_m$ has a pole, whereas $f_k$ is regular, and division by $f_k$ preserves or increases the pole. Evaluation of a nonconstant algebraic-coefficient rational function at $z$ is transcendental. Two algebraic values of $\pi\cot(\pi m\sqrt D)$ and $\pi\cot(\pi k\sqrt D)$ would have algebraic ratio, a contradiction. Neither value vanishes, since $m\sqrt D$ and $k\sqrt D$ are irrational.

The same-field argument belongs to the setting of Murty and Weatherby's Theorems 5 and 6 on bilateral series. Euler's expansion identifies each corrected series with a scalar multiple of a symmetric simple-pole series at $m\sqrt D$. Their results distinguish this quadratic case from conjectural algebraic independence of $\pi$ and $z$. [Murty and Weatherby, 2011](https://doi.org/10.1142/S1793042111004058)

## Four different squareclasses

Let $K$ be the set of complex numbers algebraic over $\overline{\mathbb Q}(\pi)$, a field of transcendence degree one over $\mathbb Q$. If $d\in E$, then $u_d=\exp(2\pi i\sqrt d)\in K$. Indeed $\cot(\pi\sqrt d)\in K$, and solving $\cot(\pi\sqrt d)=i(u_d+1)/(u_d-1)$ gives the assertion. Every rational multiple $q\sqrt d$ also has $\exp(2\pi i q\sqrt d)\in K$, since a positive integer power of this number is an integral power of $u_d$.

Use the Gelʹfond–Tijdeman algebraic-independence theorem for exponential matrices in the form recorded by Waldschmidt, Theorem 13(1). Given two separately $\mathbb Q$-linearly independent lists of lengths $r,s$ with $rs\ge2(r+s)$, some two of the numbers $\exp(x_i y_j)$ are algebraically independent. The equality case $r=s=4$ suffices. [Waldschmidt, *Elliptic Functions and Transcendence*, §1.1.5](https://webusers.imj-prg.fr/~michel.waldschmidt/articles/pdf/SurveyTrdceEllipt2005.pdf)

Suppose four distinct exceptional integers have square product. By the first part their squareclasses are distinct. In the squareclass group, of exponent two, they are $u,uv,uw,uvw$ with $v,w$ independent. Choose positive rational representatives $U,V,W$ of $u,v,w$. The numbers in
$$
B=\{1,\sqrt V,\sqrt W,\sqrt{VW}\}
$$
are linearly independent over $\mathbb Q$, since they form a basis of the biquadratic field $\mathbb Q(\sqrt V,\sqrt W)$. Use the two lists $2\pi i B$ and $\sqrt U B$. They are separately linearly independent. For any $b_1,b_2\in B$, the positive number $\sqrt U b_1 b_2$ is a rational multiple of the square root of one of the four exceptional integers. Consequently all sixteen exponentials lie in $K$. This contradicts the exponential-matrix theorem.

The same argument excludes three distinct exceptional integers with square product. Their three nontrivial squareclasses, together with the trivial class, form a subgroup of order four. Take $U=1$ in the construction above. For the trivial class, the required exponential is $\exp(2\pi i q)$ with $q$ rational, a root of unity in $K$. The four-by-four theorem again gives a contradiction.

It follows that all unordered products $d_1d_2$ with $d_i\in E$, allowing repetition, are distinct apart from equality of the unordered pairs. A repeated factor on both sides cancels. An equality $d_1^2=d_2d_3$ for distinct $d_2,d_3$ would put them in the same squareclass. An equality on four distinct factors would make their product a square. Thus $E$ is a multiplicative Sidon set. Erdős's upper bound for these sets gives the stated counting estimate. [Erdős, 1938, §2](https://users.renyi.hu/~p_erdos/1938-07.pdf)

Shawn Krisman used the multiplicative Sidon bound in a related density theorem for exceptional integers in the sequence $t^{\log t}$. That argument uses Roy's strong six exponentials theorem. Here the four squareclasses arise from the exponentials of square roots in a biquadratic field. [Krisman, 2026](https://hexagonmath.org/2611.00695v1)

## Counting the source pairs

The cases $d<0,d=0$ give transcendental values. For the first case, put $t=\sqrt{-d}$. The completed-square series is a rational translate of $(\pi t\coth(\pi t)-1)/(2t^2)$. Nesterenko's algebraic independence of $\pi$ and $e^{\pi\sqrt{-d}}$ gives transcendence. For $d=0$ the completed-square series is a rational translate of $\pi^2/6$. If $d=k^2>0$, then $a>k$, and partial fractions telescope to a finite rational sum as in the original question. These cases were already identified in the source and in the answer to the more general quadratic problem. [Related MO answer and references](https://mathoverflow.net/a/516262) · [Nesterenko, Corollary 6](https://doi.org/10.1070/SM1996v187n09ABEH000158)

Every possible counterexample therefore has $d\in E$. For $d\le X^2$ the integers $a$ with $1\le a^2-d\le X$ satisfy $\sqrt d<a\le\sqrt{d+X}$, giving at most $1+X/(2\sqrt d)$ possible pairs. With $E(t)=|E\cap[1,t]|\ll t/\log(2t)$, partial summation gives
$$
\sum_{d\in E,\,d\le Y}d^{-1/2}
=\frac{E(Y)}{\sqrt Y}+\frac12\int_1^Y\frac{E(t)}{t^{3/2}}\,dt
\ll \frac{\sqrt Y}{\log(2Y)}.
$$
For instance split the integral at $\sqrt Y$. Taking $Y=X^2$ proves the estimate for ordered pairs. The exceptional bound includes all algebraic series at nonsquare positive $d$, including possible algebraic irrational values that already satisfy the rationality equivalence.
