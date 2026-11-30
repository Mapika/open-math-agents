# Bounded preperiods along a fixed square offset

Fix a positive integer $d$ and a nonnegative integer $N$. For all sufficiently large $m$, if the Engel continued-fraction digits of $\sqrt{m^2+d}$ are periodic from index $N$, then
$$d\mid4m^2.$$
Thus for odd $d$, every sufficiently large such radicand periodic by the prescribed index already has the classified two-leading-digit expansion. In particular, for $d=3$ and $3\nmid m$, the earliest possible onset of periodicity escapes every fixed bound as $m$ increases. This allows individual sequences to be either aperiodic or eventually periodic at a later index. The theorem gives no bound independent of $N$. The case $d\mid4m^2$ but $d\nmid2m^2$ remains outside the argument. [Sykora’s original question](https://oeis.org/A233592) · [Two-digit criterion](two.md)

Use $X=m^2$. For $m$ large the initial digit is $m$, and the complete quotient at index one is
$$
 F_1=\frac{X+\sqrt{X(X+d)}}{d}=\frac{U-1}{2},
 \qquad
 U=1+\frac{2X+2\sqrt{X(X+d)}}{d}.
$$
Here $U+U^{-1}=2+4X/d$; in particular $X=\frac d4(U+U^{-1}-2)$. The two sheets of the quadratic function field $\mathbb Q(U)/\mathbb Q(X)$ are exchanged by $U\mapsto U^{-1}$. Its positive real branch has $U\to+\infty$.

**Flooring to fixed depth.** After splitting the integers $m$ into finitely many congruence classes and discarding finitely many exceptions, each complete quotient $F_j$ to any fixed depth $j\ge1$ is the value of a rational function of $U$, and its digit $q_j$ is a polynomial in $X$ with rational coefficients on that class. In fact a rational function of $U$ has a Laurent expansion at $X=\infty$ with rational coefficients and finite polynomial part $P(X)$, by the Taylor expansion of $\sqrt{1+d/X}$ at zero. The remainder tends to zero and either is identically zero or has constant strict sign for large $X$. After refining the class modulo the common denominator of $P$, the fractional part of $P(m^2)$ is constant. Hence the floor equals $P(X)$ minus a fixed rational number, with an additional subtraction of one exactly if the fractional part is zero and the remainder is negative. Passing to $F_{j+1}=q_j/(F_j-q_j)$ keeps us in $\mathbb Q(U)$. On every infinite class and for large $m$, $m^2+d$ lies strictly between successive squares. Its irrationality persists under each fractional-linear step with positive integer digit. In particular the denominator on the class cannot vanish identically. This proves the assertion by finite induction.

Take $j=\max(1,N)$, and suppose infinitely many exceptions to $d\mid4m^2$ occurred. Infinitely many would lie on one of these classes with the same rational function $F=F_j$ and polynomial $q=q_j$. The digits are nondecreasing, so periodicity gives a constant tail; all its digits equal $q$. The complete quotient then satisfies $F^2=q(F+1)$: iterating $y\mapsto q+q/y$ on $[q,q+1]$ converges to the fixed point since $q\ge q_1\to\infty$. Infinitely many distinct positive $U$ satisfying the identity force it to hold in $\mathbb Q(U)$.

Put $V=F+1$. Then $V+V^{-1}=q+2\in\mathbb Q[X]$. In particular $V$ and $V^{-1}$ are integral over $\mathbb Q[U,U^{-1}]$, since both satisfy $Z^2-(q+2)Z+1=0$. This Laurent polynomial ring is integrally closed, so both belong to it and $V=cU^h$ for a nonzero rational $c$ and an integer $h$. Along the positive branch $V\to\infty$ (the digits never decrease), thus $h>0$ and $c>0$. Invariance of $q+2$ under $U\mapsto U^{-1}$ now forces $c=c^{-1}$, hence $c=1$. This is the classical polynomial Pell/Chebyshev unit computation in a split Laurent coordinate. [Nathanson on polynomial Pell equations](https://www.theoryofnumbers.com/melnathanson/pdfs/nath1976-20.pdf)

Define $D_0=2$, $D_1=Y$ and $D_{j+1}=YD_j-D_{j-1}$. Then $D_h$ is monic in $\mathbb Z[Y]$ for $h>0$, and $D_h(U+U^{-1})=U^h+U^{-h}=q+2$. At every exceptional integer on the class, the rational $2+4m^2/d$ is therefore a root of the monic integer polynomial $D_h(Y)-(q_j(m^2)+2)$. It is an integer. This contradicts $d\nmid4m^2$ and proves the theorem.
