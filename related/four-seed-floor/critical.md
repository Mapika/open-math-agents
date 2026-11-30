# The delayed first error for Boyd's floor family starting at 4

For an integer $k\ge1$ put $u_0=4$, $u_1=16k+1$ and $u_{n+2}=\lfloor u_{n+1}^2/u_n\rfloor$. Define
$$F(x)=4+x-x^3-x^4-x^5-x^6-x^7,\quad H(x)=xF(x),\quad c_j=[x^j]\frac{F(x)}{1-kH(x)}.$$
This is the degree-eight candidate from the transition for first seed $a\ge5$ applied at the critical first seed $a=4$. Boyd posed the large-$k$ change of recurrence following equation (13). The degree-seven and degree-eight formulas are known on the neighboring parameter ranges. [Boyd, p. 338](https://doi.org/10.1093/oso/9780198536680.003.0025) · [Earlier sharp cutoff](https://github.com/Mapika/unsolved/blob/f8d3aa2fdd0fd215e6aca0da232c9be33b5fdb89/degree-transition/two-parameter.md)

Set $C=24\log(3/2)$ and $B=5/12-(91/24)\log(3/2)$. For all sufficiently large $k$ the least index $N_k$ with $u_{N_k}\ne c_{N_k}$ exists. One has
$$N_k=Ck+O(1),\qquad u_{N_k}=c_{N_k}+1.$$
More precisely there are real $e_k=O(1/k)$ with $N_k=2+\lceil Ck+B+e_k\rceil$. Consequently $N_k-Ck$ is uniformly distributed on the translated unit interval $[2+B,3+B]$ as $k$ runs through the positive integers (omitting any finite prefix). Any eventual homogeneous rational linear recurrence for this orbit has order $d\ge (C-o(1))k$ as $k\to\infty$, even allowing the onset to depend on $k$. The conclusion permits an orbit to have no such recurrence.

## A spectral gap and the initial floor tests

Write $R_0=F/4$ and $w_j=[x^j]1/R_0$. With $T=\sum_{j=0}^8w_j x^j$, the polynomial $1-R_0T$ has positive coefficients in each degree 9 through 15, with zero elsewhere. The coefficients sum to 1 since $R_0(1)=0$. These claims follow by multiplication as checked in check.py. For instance the degree-9 coefficient is $w_9$ and each higher coefficient is a sum of nonnegative contributions from the negative coefficients of $R_0$, including at least one strictly positive contribution. A root of $R_0$ in the closed unit disk must therefore have modulus one and satisfy $z^j=1$ for every $9\le j\le15$. This forces $z=1$. The root is simple since $F'(1)=-24$. The other six roots are simple as well, since $H$ and $H'$ are coprime modulo 7 (the Euclidean calculation is in the checker, and the leading coefficient of $H$ is a unit).

For $j=2,\ldots,16$ one checks $0<4w_j<1$ by rational arithmetic. The coefficients of $1-R_0T$ give a convex recurrence for $w_j$ at $j\ge17$, whose smallest argument is at least 2. Hence $0<4w_j<1$ for every $j\ge2$.

Let $t=1/k$. For small positive $t$, the equation $H(x)=t$ gives simple roots $y\sim t/4$, $p=1-t/24+O(t^2)$ and six roots $p_i$ with $|1/p_i|\le\rho<1$ uniformly, by the spectral gap. Put $q=1/y$, $\lambda=1/p$ and $D=1-kH=(1-qx)R_t$. The polynomial $R_t$ tends coefficientwise to $R_0$ since $R_t=t^{-1}y(H(x)-H(y))/(x-y)$ and $y/t\to1/4$. Write $v_j=[x^j]1/R_t$. Since $F/D=(1/D-1)/(kx)$, we have $c_{n+1}-qc_n=t v_{n+2}$. The centered second difference $d_n=2qc_{n+1}-q^2c_n-c_{n+2}=tq v_{n+2}-t v_{n+3}$ thus tends to $4w_{n+2}$ for each fixed $n$. The integer coefficients share the seeds $c_0=4$ and $c_1=16k+1$.

## Locating the first wrong floor

Partial fractions give $c_n=\sum_z A_z z^{-n}$ over the eight roots, where $A_z=t^2/(z^2 H'(z))$. The dominant amplitude $A_y\to4$, and all seven others are $O(t^2)$, uniformly as $t\downarrow0$. This gives $c_n\ge2q^n$ for every $n$ and all small enough $t$, since $q$ exceeds the modulus of every other reciprocal root. The dominant contribution disappears from $d_n$. Thus with
$$K(t)=\frac{(tq-t\lambda)^2\lambda^2}{-H'(p)},\qquad n_*(t)=\frac{\log(1/K(t))}{\log\lambda},$$
the slow real pole contributes $K(t)\lambda^n$ to $d_n$. The remaining six poles contribute $O(\rho^n)$ uniformly, because $q=O(1/t)$ and $A_{p_i}=O(t^2)$. Similarly $c_{n+1}-qc_n=O(t)(\lambda^n+\rho^n)$. The exact nonlinear defect is
$$E_n=c_{n+1}^2/c_n-c_{n+2}=d_n+(c_{n+1}-qc_n)^2/c_n.$$
Here $K(t)\to2/3$, $\log\lambda\sim t/24$, and $n_*\sim C/t$. For $0\le n\le n_*+3$, the factor $\lambda^n$ is bounded independently of $t$. Consequently for a fixed $0<\rho_1<1$ (enlarging $\rho$ if necessary) we have $E_n=K(t)\lambda^n+O(\rho_1^n)$ uniformly in this interval.

Choose an absolute integer $J$ sufficiently large. On $J\le n\le n_*/2$ the leading term lies between $K(t)$ and $\sqrt{K(t)}$, which are bounded away from 0 and 1, so $0<E_n<1$. Every $0\le n<J$ satisfies the same strict inequalities for sufficiently small $t$, by the fixed-index limit $4w_{n+2}$ and the vanishing square correction. On $n_*/2\le n\le n_*+3$, the absolute residual is bounded by $O(\exp(-c/t))$ for some $c>0$ and $E_n>0$. The derivative of $K(t)\lambda^n$ with respect to the real exponent is bounded below by an absolute positive multiple of $t$ throughout this interval. Let $\varepsilon=\exp(-c/(2t))$. Every integer $n<n_*-\varepsilon$ passes the floor test. The first integer $n\ge n_*+\varepsilon$ has $1<E_n<2$, and any intervening failing integer has $1\le E_n<2$. Thus the first failed input $n=N_k-2$ is between $\lceil n_*-\varepsilon\rceil$ and $\lceil n_*+\varepsilon\rceil$ inclusive, and its true output is precisely $c_{N_k}+1$.

Using $H'(1)=-24$, $H''(1)=-158$, and $tq=F(y)=4+t/4+O(t^2)$, inversion at the simple root gives
$$p=1-t/24-79t^2/13824+O(t^3),\quad
\log\lambda=t/24+91t^2/13824+O(t^3),\quad
\log K=\log(2/3)-5t/288+O(t^2).$$
It follows that $n_*=C/t+B+O(t)$. The bracket for $N_k$ gives the asserted ceiling with some $e_k=O(1/k)$. The Hermite–Lindemann theorem implies $\log(3/2)$ is transcendental, so the fractional parts of $Ck+B$ are equidistributed. An $O(1/k)$ perturbation can change the ceiling only on a set of natural density zero. On the other indices $N_k-Ck=3+B-\{Ck+B\}$, giving the stated distribution.

## Consequence for any eventual recurrence

The ratios $r_j=u_{j+1}/u_j$ decrease to $L\ge4k$, because an integer lower bound of $4k$ for a ratio is preserved by the floor. Also $0\le r_j-r_{j+1}<1/u_{j+1}$. Summing gives
$$0\le u_{j+1}-L u_j\le(4k-1)^{-1}.$$
Hence $u_j=C_0L^j+O(1)$ for some $C_0>0$, by summing the bounded nonnegative increments of $u_j/L^j$ with their geometric weights. Write $N=N_k$. The partial-fraction bound implies $|c_N-qc_{N-1}|=O(1/k)$ since $N\le n_*+3$ for all sufficiently large $k$ up to the harmless endpoint shift (at most $n_*+4$ gives the identical bound). At the first disagreement,
$$L-q=\frac{1+c_N-qc_{N-1}-(u_N-Lu_{N-1})}{c_{N-1}}>0.$$
The numerator tends to 1; in particular $0<L-q\le2(4k)^{-(N-1)}$ for all large $k$, using $q>4k$ (as $tq=4+t/4+O(t^2)$).

If an eventual rational recurrence of order $d$ exists, the abelian group generated by all shifts of the recurrent integer tail injects into $\mathbb Z^d$ via its first $d$ entries. It is a free finite-rank group. Its shift endomorphism gives a monic integral annihilator of degree at most $d$. Since the rational tail series has a pole at $1/L$ and its deviation from a geometric series is analytic in the open unit disk, $L$ is an algebraic integer of degree $d'\le d$, and every other conjugate of $L$ has modulus at most 1 (all their reciprocals would also be poles). The monic integral polynomial $P(v)=v^8(1-kH(1/v))$ has root $q$, with seven other roots of absolute value $<2$ for all sufficiently large $k$. Since $L>q$, its resultant with the minimal polynomial of $L$ is a nonzero integer. Bounding the factors in the product of root differences gives
$$1\le (L-q)(6k)^{d'+6}\,3^{7(d'-1)},$$
since $L,q\sim4k$. Inserting the upper bound on $L-q$ and taking logarithms yields $d\ge (C-o(1))k$.
