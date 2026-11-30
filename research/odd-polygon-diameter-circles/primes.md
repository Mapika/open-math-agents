# Shannon's diameter circles are simple for every prime polygon

**Theorem.** Let $p$ be an odd prime. For the regular $p$-gon, every intersection of at least two diameter circles away from the polygon vertices belongs to exactly two circles. More generally, this conclusion holds for every polygon size $n>1$ all of whose prime factors exceed $12^5$.

Scott R. Shannon conjectured this for all odd polygon sizes in [OEIS A358746](https://oeis.org/A358746). We use the five- and six-endpoint residuals $F_5,F_6$ and their geometric converses from [the preceding reduction](circles.md). That reduction also excludes triples with fewer endpoints. The present proof is written mathematics. The [Lean file](DiameterCircles.lean) formalizes the preceding geometric reduction.

## Prime order and coefficient sums

Write the endpoints as $p$th roots of unity. For either residual $F$, substitute powers of an indeterminate $X$ for the endpoints and reduce exponents modulo $p$. The resulting polynomial of degree less than $p$ has integer coefficients. If a triple intersection exists, it vanishes at a primitive $p$th root, so is a constant multiple of $1+X+\cdots+X^{p-1}$. Its value at $1$ is zero: both residuals vanish when all endpoints equal one. Consequently every coefficient is zero over the integers.

For five distinct endpoints, rotate the common endpoint $a$ to $1$ and denote the others by $b,c,e,f$. Expanding the projection residual gives constant term $4$. Its complete list of negative terms consists of $-bc,-1/(bc)$ and the twelve terms $-d/h,-h/d$ with $d\in\{e,f\}$, $h\in\{1,b,c\}$. The twelve ratios differ from $1$, since the endpoints are distinct. Only two negatives can contribute to the identity coefficient, which is at least $2$. This contradicts coefficient cancellation.

## Six endpoints and two low-degree coefficients

Suppose first that $p\ge11$. Work in the truncated polynomial ring $\mathbb F_p[t]/(t^9)$. Sending an exponent $h\in\mathbb F_p$ to $E(h)=\sum_{j=0}^{8} h^j t^j/j!$ is a group homomorphism from addition to multiplication, by the binomial theorem. The zero coefficient sums imply that $F_6$ evaluated on these truncated exponentials vanishes. This remains true after translating all six exponents by a common field element: on the original polygon this rotates all six endpoints and preserves the triple intersection.

Let $s_i$ and $r_i$ be the sum and product of the two exponents in chord $i$. Use the rows $(u_i,v_i,g_i)$ from the reduction, evaluated at $E(h)$. Translating the two unknowns in the circle equation by $1$ gives rows $(u_i-2,v_i-2,h_i)$ with $h_i=g_i-u_i-v_i+2$. It leaves the residual unchanged: the determinant is still $D$, and the new Cramer numerators are $U-D,V-D$. For vectors of three entries define
$$
[A,B]=(A_2-A_1)(B_3-B_1)-(A_3-A_1)(B_2-B_1).
$$
Put $A_i=s_i^2-2r_i$. The expansions needed are
$$
u_i-2=-s_i t+\tfrac12 A_it^2+O(t^3),\quad
v_i-2=s_i t+\tfrac12 A_it^2+O(t^3),\quad
h_i=-2r_it^2+O(t^4).
$$
The last expression is even. It follows either by expanding $g_i=E(x-y)+E(y-x)$ for the chord exponents $x,y$, or from $g_i=u_iv_i-2$.

Now $D=[u-2,v-2]=-[s,A]t^3+O(t^4)$. The two translated numerators are $[h,v-2]$ and $[u-2,h]$, both $2[s,r]t^3+O(t^4)$. Thus the coefficient of $t^6$ in $F_6$ is $8[s,r]^2$. Its vanishing forces $[s,r]=0$ in the field.

If all three sums $s_i$ are equal, the actual products of the two complex endpoints are equal on all three chords. Their three nonzero midpoints are therefore on the same line through the origin. They are distinct, and three distinct collinear midpoints cannot have a common point on their diameter circles, by the strictly quadratic height argument in the preceding reduction. If just two sums coincide, $[s,r]=0$ forces the corresponding products $r_i$ to coincide. The two exponent pairs then have the same monic quadratic and hence are the same unordered pair, contrary to the six distinct endpoints.

It remains that all three sums are distinct. The points $(s_i,r_i)$ are collinear, so $r_i=H s_i+K$. Translate every exponent by $-H$. The new products all equal $m=K+H^2$ and the new sums are still distinct. The six translated exponents remain distinct, so $m\ne0$: otherwise every pair would contain zero.

In these translated variables the differences of the $h_i$ start at order four, hence both translated Cramer numerators start at order five. Only $h_1D^2$ can contribute to the coefficient of $t^8$ in the residual. Since $[s,A]=[s,s^2]$ for constant product, that coefficient is
$$
  -2m\,[s,s^2]^2=-2m\,\prod_{i<j}(s_j-s_i)^2.
$$
It is nonzero, the final contradiction. The small odd primes $3,5,7$ are included in the [exact finite-field verification](verification.txt). This proves the prime-order assertion.

## Composite orders with large prime factors

Suppose a counterexample has order $n$ with all its prime factors larger than $12^5$. Use the lattice argument of [the finite-bound proof](circles.md). Each minimal vanishing subsum has at most 7168 terms. By Mann's theorem all monomials within a block have the same value, since every ratio has order dividing $n$ and dividing the product of primes at most 7168. Thus the original character kills the lattice $L$ of within-block exponent differences. Its saturation index has largest Smith invariant $s\le12^5$, coprime to $n$, so the character also kills $L^{\rm sat}$. Distinct endpoints have distinct exponent images in the free abelian group $\mathbb Z^d/L^{\rm sat}$. The residual is identically zero in its integral group ring, as the coefficients in each block sum to zero. [Mann's theorem](https://doi.org/10.1112/S0025579300005210)

Choose an integer linear functional on this free group taking distinct values on the finitely many endpoint images. Such a functional exists by avoiding the finitely many hyperplanes of equalities. Choose a prime larger than the absolute values of all nonzero pairwise differences and larger than 7. Reducing the functional modulo this prime preserves all distinct endpoints, and sending its values to powers of a primitive root preserves the residual identity. The geometric converses in the preceding reduction give a counterexample of prime order. This contradicts the prime theorem. Composite orders with small prime factors are the remaining unrestricted case.
