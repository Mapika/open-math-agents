# Coefficients of powers of the generalized cosine

Let $p\ge3$ be an integer. Take the analytic germ $S$ inverse to $s\mapsto\int_0^s(1-u^p)^{-1/p}\,du$ at zero, and let $C=S'$. All powers below use the germ with value one at zero. Put
$$
\rho=\frac{\pi}{p\sin(\pi/p)},\qquad D=\frac{(p-1)\rho}{p},\qquad b_n(\lambda)=[z^{pn}]C(z)^\lambda .
$$
For $\lambda>0$ and $a=\lambda/(p-1)\notin\mathbb Z$,
$$
 b_n(\lambda)\sim \rho^{-pn}\frac{D^a}{\Gamma(-a)} n^{-1-a}.
$$
For $a$ a positive integer, put $b=a+p/(p-1)$. Then
$$
 b_n(\lambda)\sim -\rho^{-pn}\frac{\lambda(p-1)D^b}{p(2p-1)\Gamma(-b)} n^{-1-b}.
$$
For any real $\lambda$, all exponential Taylor coefficients of $C^\lambda$ are integers if and only if $(p-1)!\lambda$ is an integer.

For $p=4$ these formulas prove Václav Kotěšovec's September 2026 conjecture for Paul Hanna's sequence and give the asymptotic for Peter Bala's integral sixth root. The radius of the generalized sine and its holomorphic continuation were studied by Girg and Kotrla and by Ding, respectively. Ding's Theorem 2 describes the univalent continuation, with the germ here given by his case $k=1$. Kotrla gives exact finite coefficient formulas. We give a direct argument for the boundary control used in coefficient extraction. For odd $p$ our claims concern the analytic germ defined by the stated inverse integral, equivalently the expansion from the positive real axis. [A258900](https://oeis.org/A258900) · [Girg and Kotrla](https://doi.org/10.21136/MB.2015.144328) · [Ding](https://arxiv.org/abs/2106.15109) · [Kotrla](https://ejde.math.txstate.edu/Volumes/2018/135/kotrla.pdf)

## The boundary of the power series disk

Write $T=S/C$. The inverse function rule gives $C^p+S^p=1$ and then
$$
 T'=1+T^p,\qquad T(0)=0,\qquad C=(1+T^p)^{-1/p}.
$$
These identities for $p=4$ are given by Hanna. They also identify the analytic series with every sequence quantified in the registered statement. Indeed its two formal series satisfy $S'=C$, $C(0)=1$ and $C^4+S^4=1$. The same differentiation and unit division give the displayed equation for $T$. It uniquely determines successive coefficients from its zero constant term, and $C(0)=1$ selects the unique fourth root. [A258901](https://oeis.org/A258901) · [registered statement](https://github.com/lefttosolve2/open-math-agents/blob/main/statements/oeis-a258900.lean)

Coefficient comparison gives nonnegative Taylor coefficients for $T$, with first terms $z+z^{p+1}/(p+1)$. Uniqueness gives $T(\omega z)=\omega T(z)$ when $\omega^p=1$, and $C$ is invariant under these rotations. The increasing real solution runs to infinity at $\int_0^\infty dt/(1+t^p)=\rho$ by Euler's beta integral. It is analytic at every real point strictly between zero and $\rho$. Pringsheim's theorem on nonnegative power series therefore gives radius exactly $\rho$. [Flajolet and Sedgewick, Theorem IV.6](https://algo.inria.fr/flajolet/Publications/book.pdf)

Fix $\theta$ with $e^{ip\theta}\ne1$ and $0<r_0<\rho$. The terms of degrees $1$ and $p+1$ give strict triangle inequality $|T(r_0e^{i\theta})|<T(r_0)$. Set $v(r)=|T(re^{i\theta})|$. Its upper right derivative is at most $1+v(r)^p$, also at zeros. Thus $\int_{v(r_0)}^{v(r)} dt/(1+t^p)\le r-r_0$. Since $\int_{v(r_0)}^\infty dt/(1+t^p)>\rho-r_0$, $v$ stays bounded on $[r_0,\rho)$. The differential equation then bounds the derivative of $T$ on that segment; its endpoint limit exists and the analytic initial value theorem extends $T$ across that point. Uniqueness of the same equation prohibits $T^p=-1$ at any ordinary point of this continuation, since such an initial value produces a constant solution. Hence $C$ and $C^\lambda$ are analytic there and on the open disk, using the logarithm normalized at zero. Their only possible boundary singularities are the $p$ rotations of $\rho$.

## The two coefficient scales

On the positive approach to $\rho$ put $w=1/T$. Separation gives
$$
 \rho-z=\int_0^w\frac{v^{p-2}}{1+v^p}\,dv
 =\frac{w^{p-1}}{p-1}\left(1-\frac{p-1}{2p-1}w^p+O(w^{2p})\right).
$$
Writing $u=((p-1)(\rho-z))^{1/(p-1)}$ with the real positive branch, analytic inversion at zero gives
$$
 w=u\left(1+\frac{u^p}{2p-1}+O(u^{2p})\right),\qquad
 C=w(1+w^p)^{-1/p}
   =u\left(1-\frac{p-1}{p(2p-1)}u^p+O(u^{2p})\right).
$$
The inversion uses a germ $u=wH(w^p)$ with $H(0)=1$; the inverse has the same rotational symmetry. These convergent expansions continue into a punctured disk slit along the outward ray from $\rho$. Rotation gives the other local charts.

Let $F(y)=\sum_{n\ge0}\rho^{pn}b_n(\lambda)y^n$. It agrees near $y=1$ with $C(\rho y^{1/p})^\lambda$. The rotational invariance identifies all lifts. The preceding local continuations cover the unit circle apart from $1$; compactness away from the slit chart and uniqueness on overlaps provide a dented disk $|y|<1+\eta$, $y\ne1$, $|\arg(y-1)|>\phi$ for some $\eta>0$, $0<\phi<\pi/2$. In this chart, putting $h=1-y$, we have $(p-1)(\rho-z)=D h(1+O(h))$, with an analytic unit multiplying $Dh$. For nonintegral $a$ it follows that $F(y)=D^ah^a+O(h^{a+1})$. Singular coefficient transfer gives the first equivalent. [Flajolet and Sedgewick, Theorems VI.1 and VI.3](https://algo.inria.fr/flajolet/Publications/book.pdf)

For integral $a$ the first term $((p-1)(\rho-z))^a$ is analytic near $y=1$. The next term in $C^\lambda$ is
$$
 -\frac{\lambda(p-1)}{p(2p-1)}((p-1)(\rho-z))^{a+p/(p-1)} .
$$
After subtracting a finite Taylor polynomial of the analytic first term at $y=1$, large enough to leave $O(h^{b+1})$, the singular term equals $-\lambda(p-1)D^b h^b/(p(2p-1))+O(h^{b+1})$. Here $b$ is nonintegral and the polynomial has finite coefficient support. Transfer gives the second equivalent.

## The registered constant

For $p=4$ and $\lambda=1$, the registered coefficients are $a(n)=(4n)!b_n(1)$. We have $\rho=\pi/(2\sqrt2)$ and $D=3\rho/4$. Stirling's formula gives $(4n)!/(n!)^4\sim 2\,2^{8n}/(2\pi n)^{3/2}$. Substituting $\Gamma(-1/3)=-3\Gamma(2/3)$ and $\Gamma(1/3)\Gamma(2/3)=2\pi/\sqrt3$ yields
$$
 a(n)\sim-\frac{\Gamma(1/3)}{2^{8/3}3^{1/6}\pi^{13/6}}
              \frac{2^{14n}(n!)^4}{\pi^{4n}n^{17/6}}.
$$

## Integral exponential coefficients

For a series $H(z)$ write $H_N=N![z^N]H$. Products of series with integral exponential coefficients again have integral exponential coefficients by the binomial convolution. The equation $T'=1+T^p$ consequently gives $T_N\in\mathbb Z$ by induction. More generally if $H_0=0$ and all $H_N$ are integers, then $H^r/r!$ has integral exponential coefficients for every positive integer $r$. Indeed its $N$th exponential coefficient sums $\prod_{B\in\pi} H_{|B|}$ over unordered partitions $\pi$ of $N$ distinct labels into $r$ nonempty blocks. [Han and Liu on generalized tangent numbers](https://arxiv.org/abs/1707.08882)

The logarithmic derivative gives $(C^\lambda)'=-\lambda T^{p-1} C^\lambda$. If $(p-1)!\lambda$ is integral then $\lambda T^{p-1}$ has integral exponential coefficients by the partition identity, and the differential equation proves integrality by induction starting from one. Conversely the first nonconstant term in $C^\lambda$ is $-\lambda z^p/p$, so its $p$th exponential coefficient is $-\lambda(p-1)!$. This proves the criterion, including Bala's $p=4,\lambda=1/6$ case.
