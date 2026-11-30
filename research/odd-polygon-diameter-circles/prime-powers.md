# Residue obstructions for prime-power polygons

Let $n=p^r$ with $p$ an odd prime and $r\ge2$. Suppose three circles determined by six distinct vertices of a regular $n$-gon have a common point. Write the six vertices as powers of $\xi=\exp(2\pi i/n)$ and reduce their exponents modulo $p$. The following restrictions apply to the resulting three unordered pairs.

1. For $p\ge13$, two of the pairs coincide as unordered multisets, or all three pairs contain one common residue.
2. For $p\ge7$, the six exponents cannot occupy exactly two residue classes.

If all six exponents lie in one residue class, a rotation embeds the same circles in a regular $(n/p)$-gon. These restrictions thus apply at the smallest power of $p$ realizing a triple. Scott R. Shannon posed the all-odd problem. We use the three-chord determinant and the prime-polygon order-six and order-eight identities from the preceding analysis. The cyclotomic polynomial of a prime power and its Galois action are classical. [OEIS A358746](https://oeis.org/A358746)

## Reduction modulo the residue characteristic

Write $F$ for the six-endpoint residual of the three unit chords. After clearing a monomial denominator, concurrence makes its one-variable specialization divisible over the integers by $\Phi_{p^r}$. In characteristic $p$ this cyclotomic polynomial equals $(X-1)^{p^{r-1}(p-1)}$. The same Laurent specialization therefore vanishes in $\mathbb F_p[X]/(X^p-1)$, where $X$ is a unit. Negative exponents and the initial monomial denominator have no effect on this conclusion.

For $p\ge13$ send $X$ to $\sum_{j=0}^{12}t^j/j!$ modulo $t^{13}$. Exponentiation there sends each residue $x$ to $E(x)=\sum_{j=0}^{12}x^jt^j/j!$. In each chord let $s_i=x_i+y_i$ and $a_i=x_iy_i$ in $\mathbb F_p$. The degree-six coefficient proves that the three points $(s_i,a_i)$ are collinear. If precisely two sums agree, their products agree as well, so the corresponding monic quadratics have the same root multisets. If all sums are distinct, translating all six exponents makes all products equal to a constant $m$; the degree-eight coefficient is $-2m\prod_{i<j}(s_j-s_i)^2$. Consequently $m=0$, so all three pairs contain the same residue before translation.

For equal sums $s_i=s$, put $T=E(s)$ and $v_i=E(x_i)+E(y_i)$. The inverse sums satisfy $u_i=v_i/T$ and the constant terms of the three circle rows are $g_i=v_i^2/T-2$. The Cramer determinant is zero, and substitution gives
$$
 F=-2 T^{-3}\prod_{i<j}(v_i-v_j)^2 .
$$
Each difference starts at order two with coefficient $a_j-a_i$. Thus the degree-twelve coefficient is $-2\prod_{i<j}(a_j-a_i)^2$, which forces two products to agree. This proves the first assertion, including repeated roots within a pair.

## Two residue classes

Color one class moving and the other stationary. Multiply every moving endpoint by $z$ and call the resulting Laurent polynomial $F(z)$. The automorphisms $\xi\mapsto\xi^{1+jp^{r-1}}$ rotate each class by a constant. Removing the common rotation leaves every $p$th root as a possible relative rotation $z$, and $F(z)$ vanishes at all of them. Each monomial in the residual has total exponent zero and exponent-vector $\ell^1$ norm at most six. Its exponent of $z$ lies between $-3$ and $3$. For $p\ge7$ the polynomial $z^3F(z)$ of degree at most six must therefore vanish identically.

Call a chord mixed if it has one endpoint of each color. To a mixed chord assign the ratio of its stationary endpoint to its moving endpoint at $z=1$. Suppose some ratio occurs exactly once. Set $z$ equal to the negative of this ratio. Precisely one of the chords is now antipodal and its circle is the unit circle. The moving vertices are negatives of odd-order roots, the stationary vertices have odd order, and all six remain distinct. Each of the other two circles meets the unit circle only at its own two endpoints. Therefore the three circles have no common point.

If mixed chords occur and no ratio is unique, the two or three mixed chords have the same ratio. Set $z$ equal to that ratio. The mixed chords collapse to different singletons at their distinct stationary endpoints. Their circles cannot meet. Any remaining chord has distinct ends and midpoint strictly inside the unit disk, so all three midpoints are again distinct.

If there are no mixed chords, after interchanging the colors if necessary there are two fixed circles and one moving circle. Distinct fixed chords give different nonzero midpoints, so the fixed circles have at most two common points. The moving circle has a nonzero midpoint $w$ and radius $\rho\ne|w|$; equality would mean its two original odd-order endpoints differed by a factor $\pm i$. For a fixed point $q\ne0$, the equation $|q-zw|=\rho$ has at most two unit solutions $z$, and $q=0$ is excluded for every $z$. Choose a unit $z$ avoiding all those solutions and avoiding the finitely many angles at which midpoints coincide.

In each case there are three different midpoints and no common point. For arbitrary chords of the unit circle, including diameters and zero-length chords, the residual vanishes for different midpoints exactly when the circles have a common point. Indeed, nonsingular Cramer numerators are conjugates after division by the determinant. In the singular case the distinct midpoints $w_i$ are collinear and their heights $4|w_i|^2-2$ are strictly quadratic along that line, which makes the residual nonzero. This contradicts the identity $F(z)=0$ and proves the second assertion.
