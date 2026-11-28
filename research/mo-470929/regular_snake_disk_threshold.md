# The exact length threshold for the regular-snake Ehrhart root disk

Let an alternating word have length $n-1$ in the letters L and R, excluding the initial empty symbol. Use the disk centered at $-(n+3)/2$ of radius $(n+1)/2$. This convention agrees with the symmetry and the two extreme forced roots in Theorem 2.9 of Lee, Vindas-Meléndez and Wang.

**Theorem.** All roots lie in the closed disk for word lengths zero through eight. At every word length nine or greater, at least one root lies strictly outside. The thresholds concern regular (alternating) snakes. Zeng's withdrawn preprint already reported individual counterexamples at word lengths nine and ten. The theorem classifies every length. [Source paper](https://doi.org/10.1016/j.disc.2026.115072) · [Prior finite claim](https://doi.org/10.2139/ssrn.7407318)

## An exact recurrence for the sign of a moment

Put $u=2t+n+3$, and remove one copy of each forced root $t=-1,\ldots,-n-2$ from the Ehrhart polynomial. The remaining monic polynomial has degree $n$. Let $S_n$ be the sum of the eighth powers of its $u$-roots. Write $h_n(z)=\sum_i D(n-i,i)z^i$ for the order numerator from Theorem 4.8 of the source and $Z_n=h_n(1)>0$. If
$$
F_n=Z_n^4\bigl(-S_n-n(n+1)^8\bigr)>0 ,
$$
some residual root satisfies $|u|>n+1$, by the triangle inequality. We prove this for each $n\ge18$ by a finite sign certificate for a recurrence, then use exact disk tests for $1\le n\le17$.

We first bound the order of an annihilating recurrence. With $d=2n+2$, write $Q_s(u)=\prod_{j=1}^s(u+2j-s-1)$, and let $Y$ take value $n-2i$ with probability $[z^i]h_n(z)/Z_n$. The binomial expansion of the Ehrhart polynomial gives its full monic polynomial in $u$ as $\mathbb E Q_d(u+Y)$, with known factor $Q_{n+2}$. The source recurrence for Delannoy numbers gives the unnormalized moment generating function explicitly:
$$
Z_n\mathbb E e^{zY}
=\frac{\lambda_+(z)^{n+1}-\lambda_-(z)^{n+1}}{\lambda_+(z)-\lambda_-(z)},\qquad
\lambda_\pm(z)=\cosh z\pm\sqrt{1+\cosh^2 z}.
$$
Indeed $h_0=1$, $h_1=1+z$, and $h_n=(1+z)h_{n-1}+z h_{n-2}$. Write $r_\pm=1\pm\sqrt2$. Both eigenvalues are nonzero even analytic functions near zero, as is their difference. For each $j$, $Z_n\mathbb E Y^{2j}$ is the sum of $r_+^n$ and $r_-^n$ times polynomials in $n$ of degree at most $j$. To see the bound, expand $(\lambda_\pm(z)/r_\pm)^{n+1}=(1+O(z^2))^{n+1}$ through $z^{2j}$ by the binomial formula. The fixed reciprocal of their difference preserves the bound. Odd moments vanish.

The coefficient at depth $2i$ in $Q_d$ is polynomial in $n$ of degree at most $3i$, and the odd-depth coefficients vanish. Indeed its power sum of order $2s$ has degree at most $2s+1\le3s$ by summation of integer powers, and Newton's identities preserve the bound at depth $2i$. Expanding $Q_d(u+Y)$ now shows that $Z_n$ times its averaged depth-$2i$ coefficient is a sum of the same two exponentials times polynomials of degree at most $3i$. A term with the depth-$2j$ coefficient of $Q_d$ has an extra binomial polynomial of degree $2i-2j$ and a moment of degree at most $i-j$ after normalization is cleared. The bounds add to $3i$.

By Newton's identities, the eighth power sum of the full polynomial is a sum of products of at most four averaged coefficients, with depths adding to eight. Multiplication by $Z_n^4$ clears all denominators. The eighth power sum of the removed factor is polynomial in $n$ of degree at most nine, as is $n(n+1)^8$. Hence $F_n$ is of the form
$$
\sum_{j=0}^4 \bigl(r_+^{4-j}r_-^{j}\bigr)^n P_j(n),\qquad \deg P_j\le12 .
$$
In particular this conclusion is exact, including the subdominant eigenvalue.

For each parity $e\in\{0,1\}$ let $f(m)=F_{2m+e}$ and let $E$ denote forward shift in $m$. Since $r_-=-1/r_+$, the five bases of this parity subsequence in increasing order are
$$
577-408\sqrt2,\quad 17-12\sqrt2,\quad 1,\quad
17+12\sqrt2,\quad 577+408\sqrt2 .
$$
All are positive. The product of the 65 operators $E-\rho$, using each listed base $\rho$ thirteen times, annihilates $f$ because one such difference lowers the polynomial degree at its own base by one. Write $f_0=f$ and apply the operators in that order to form $f_1,\ldots,f_{65}$. The accompanying exact calculation finds, for both parities,
$$
f_0(9)>0,\qquad f_j(9)\ge0\quad(1\le j<65).
$$
These finitely many signs imply $f_0(m)>0$ at every $m\ge9$. Descend from $f_{65}=0$, using $f_j(m+1)=\rho f_j(m)+f_{j+1}(m)$ and the initial signs. At $j=0$ strict positivity propagates. This is the unbounded part of the certificate.

## Finite cases and replay

The certificate uses integer polynomial products for the initial values. In the $i$th Delannoy summand the residual polynomial after division by the forced factor is the product of $u+2j-n-3$ for $j=1-i,\ldots,0$ and $j=n+3,\ldots,2n+2-i$. These intervals are the two ends left after deleting $j=1,\ldots,n+2$ from the full factor range. Averaging their coefficients with the Delannoy weights and applying Newton's identities computes $S_n$ exactly. The shift calculation stores elements of $\mathbb Z[\sqrt2]$ as integer pairs and determines their signs by integer comparison and squaring.

For $1\le n\le17$ form the entire residual polynomial in the scaled variable $u/(n+1)$. Given its real coefficient row with leading $a$ and constant $b$, stop with an outside root if $|b|>|a|$ by the product of roots. For $|b|<|a|$ reduce $p(x)$ to $(a p(x)-b x^{\deg p}p(1/x))/x$. This step preserves strict containment in the unit disk in both directions by Rouché's theorem on the unit circle when there are no boundary roots. A boundary root of $p$ remains one of the reduction since the coefficients are real. Conversely a unit root of the reduction forces a root of $p$ there since $|a|>|b|$. Closed-disk containment also passes from $p$ to the reduction, by approximating $p$ with polynomials whose roots are slightly contracted. Thus a later outside-root verdict proves strict escape for the original polynomial, even in the presence of other boundary roots.

For $n=1,\ldots,9$, all reductions reach a nonzero constant with strict inequalities. For $n=10,\ldots,17$, all encounter $|b|>|a|$ after respectively $6,7,8,9,10,11,12,13$ reductions. The removed forced roots themselves lie in the closed disk. Together with the two infinite tails this proves the theorem. [Exact certificate, Python standard library](regular_snake_disk_threshold.py)
