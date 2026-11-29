# The coefficients of Hanna’s reverted theta series

**Theorem.** Let $A(x)=\sum a_nx^n$ be the zero-constant solution of
$\sum_{j\ge0}(-1)^jA(x)^{j^2}=1-x-x^2$. With $\rho=(\sqrt3-1)/2$,
$$
 a_n\sim\frac{\pi^2}{4}\,\frac{\rho^{-n}}{n(\log n)^2}.
$$
In particular the coefficients are eventually positive and their $n$th roots converge to $1+\sqrt3$, as conjectured by Václav Kotěšovec for Paul D. Hanna’s sequence. An earlier discussion gives Lagrange-inversion formulas for reversion of a Jacobi theta series. The quadratic substitution here affects which inverse singularities can dominate. [OEIS A393880](https://oeis.org/A393880) · [Related series reversion](https://mathoverflow.net/questions/396875/closed-formula-for-reversion-of-jacobi-theta-series).

Put $z=x+x^2$, $w=1-2z$, and $T(q)=\sum_{j\ge1}(-1)^{j-1}q^{j^2}$. The equation is $T(q)=z$, or $\theta_4(0,q)=w$. Since $T'(0)=1$, an analytic inverse at the origin exists, with the specified unique formal expansion. The registered fixed-point iteration computes its coefficients: on inputs with zero constant term the nonlinear part, starting at degree four, raises the order of a difference by at least three, and at precision $n$ each omitted power has degree greater than $n$. [Registered formulation](https://github.com/lefttosolve2/open-math-agents/pull/64503).

We construct the same branch throughout $|x|<367/1000$ slit along the real interval $x\ge\rho$. This radius strictly exceeds $\rho$.

### The region away from the cusp

For $|x|\le0.367$ and $|w|\ge0.78$ the two polynomial bounds
$$|z|<0.49,\qquad |c|<0.45,\qquad c=z+z^4$$
hold. The accompanying [exact rational certificate](cover.py) covers the square of half-width $3/8$ by dyadic squares. For a center $x_0$ and half-width $h$ use $d=3h/2$ as a bound for $|x-x_0|$. Discard the square if $|x_0|>0.367+d$. Writing $z_0=x_0+x_0^2$, bound $|z-z_0|\le d(1+2\cdot0.367+d)=e$ for all relevant points. A square wholly inside $|w|<0.78$ is also discarded. Once $|z_0|+e<0.49$, use $|c-c_0|\le e(1+4\cdot0.49^3)$ to certify the second inequality. The checks use squared rational norms and require positive margins before squaring. The non-discarded successful squares at depths 3 through 8 number 30, 40, 62, 80, 66 and 12, respectively.

On $|q|\le0.51$ one has $|1-T'(q)|<0.574$, by summing $4r^3+9r^8+\sum_{m\ge16}mr^{m-1}$ at $r=0.51$. Thus $T$ is injective on this disk by integration on a segment. Also $|T(c)-z|<0.025$, since $|c-z|=|z|^4$ and the triangle inequality gives the upper bound
$$
0.49^4(0.45+0.49)(0.45^2+0.49^2)+0.45^9+\frac{0.45^{16}}{1-0.45}.
$$
Consequently $q\mapsto z+q-T(q)$ is a contraction of the closed disk $|q-c|\le0.06$ into itself, since $0.025+0.574\cdot0.06<0.06$. The unique root in $|q|\le0.51$ is analytic on the open far region $|w|>0.78$ by the implicit function theorem.

### The region near the cusp

Set $K=\pi^2/4$, $C=4/\sqrt\pi$, and $q=\exp(-K/\lambda)$. The Jacobi imaginary transformation gives, for $\Re\lambda>0$,
$$
 \theta_4(0,q)=C\sqrt\lambda\, e^{-\lambda}(1+E(\lambda)),\qquad
 E(\lambda)=\sum_{j\ge1}e^{-4j(j+1)\lambda}.
$$
Here the positive-real square root continues to the right half-plane. [DLMF §20.7(viii)](https://dlmf.nist.gov/20.7#viii).

For $0<|w|<0.84$, $|\arg w|<\pi$, take $L=\log(C/w)$ and principal logarithms. The mapping
$$
 \lambda\longmapsto L+\tfrac12\log\lambda+\log(1+E(\lambda))
$$
is a strict contraction of the closed half-plane $\Re\lambda\ge3/4$ into itself. Indeed $4j(j+1)$ are distinct positive multiples of 8, so there $|E|\le\sum_{j\ge1}e^{-6j}<0.0025$ and $|E'|\le8\sum_{j\ge1}je^{-6j}<0.021$. The real part of the image exceeds $\log(C/0.84)+\tfrac12\log(3/4)+\log(1-0.0025)>3/4$. The absolute derivative is bounded by $2/3+0.021/(1-0.0025)<0.69$. Its analytic fixed point gives a near branch $q$ which satisfies the exact theta equation.

The two branches agree for real $0.78<w<0.84$. Here the near fixed point is real and lies in $[3/4,3]$, because the contraction maps that interval into itself. Thus $q\le e^{-K/3}<0.51$, within the far branch’s uniqueness disk.

They also agree throughout their overlap in $|x|<0.367$. To check connectedness, write $s=|w|\in(0.78,0.84)$ and $U=|3-2w|$. There $x=(\sqrt{3-2w}-1)/2$ with principal square root since $\Re(1+2x)>0$. Along an arc of constant $s$,
$$
4|x|^2=U+1-\frac{\sqrt{(U+3)^2-4s^2}}{\sqrt3}.
$$
The right side increases with $U$ since $(U+3)^2>6s^2$, and $U$ increases with $|\arg w|$ up to $\pi$. Moving to the positive axis therefore stays inside the disk. The positive radial segment in the overlap is connected, so the identity theorem glues the branches. Finally $\Im w=-2(1+2\Re x)\Im x$. On the whole $x$-disk the preimage of the slit $w\le0$ is exactly the indicated positive real interval. The glued function agrees at $x=0$ with the defining germ.

### Transfer of the derivative

In a fixed dented neighborhood of $\rho$ take $u=x/\rho$ and $\ell=\log(e/(1-u))$. As $u\to1$, the simple zero of $w$ gives $L=\ell+O(1)$ and $-w'(x)/w(x)\sim1/(\rho(1-u))$. In the contraction equation the imaginary part of $\lambda$ stays bounded (the imaginary parts of all three terms on the right are bounded). Its real part tends to infinity, and $\lambda=L+O(\log|L|)$ by that same equation. Hence $q\to1$, $E,E'\to0$, and differentiating the analytic fixed-point identity yields
$$
 A'(x)=\frac{qK}{\lambda^2}
 \frac{-w'(x)/w(x)}{1-\frac1{2\lambda}-\frac{E'(\lambda)}{1+E(\lambda)}}
 \sim \frac{K}{\rho(1-u)\ell^2}.
$$
All equivalents hold throughout the dented domain, since $\arg w$ stays bounded and the analytic continuation extends beyond every other point of $|x|=\rho$. The logarithmic transfer theorem (including little-oh transfer at pole exponent one) gives $[u^m]A'(\rho u)\sim (K/\rho)(\log m)^{-2}$. As the coefficient is $(m+1)a_{m+1}\rho^m$, the stated equivalent follows. [Flajolet and Odlyzko, *Singularity Analysis of Generating Functions*](https://doi.org/10.1137/0403019).
