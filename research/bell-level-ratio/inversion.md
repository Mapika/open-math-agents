# An inverse-iterate integral for the Bell leading constant

Write $f(x)=e^x-1$, $g(y)=\log(1+y)$, and $P(z)=2/\log(1+2/z)$, choosing the analytic logarithm on the right half-plane with its real values on the positive axis. Put $B_0(z)=z+\frac13\log z$. The following contour formula uses the positive constant $C(1)=\lim_{H\to\infty}H^{1/3}P(H,1)$ of the common-cutoff theorem. Here $P(H,1)$ denotes the Poisson mean of the gap weight, distinct from the complex map $P(z)$.

Suppose $R>0$ is such that on $\Re z\ge R$ one has
$$
 \Re(P(z)-z)\ge1/2,\qquad |B_0(P(z))-B_0(z)-1|\le M/|z|^2 .
$$
The finite certificate uses $R=37$. Then
$$
 \psi(z)=\lim_{j\to\infty}(B_0(P^{\circ j}(z))-j)
$$
exists there and
$$
 C(1)=\frac1{2\pi}\int_{-\infty}^{\infty}
           \frac{\exp(\psi(R+it))}{(R+it)^2}\,dt .
$$

Indeed write $F=f^{\circ H}$ and let $V_H=e^H P(H,1)$. The gap-word coefficient identity gives $V_H=\sum_{r\ge0}2^r[x^{r+1}]F(x)/r!$. Cauchy's coefficient formula and the uniformly convergent exponential on a small circle give
$$
 V_H=\operatorname{Res}_{x=0}\,F(x)x^{-2}e^{2/x}\,dx
     =\frac12\operatorname{Res}_{x=0}\,F'(x)e^{2/x}\,dx.
$$
The second equality uses integration by parts on the closed contour. Near zero $F'(0)=1$ and the inverse germ is $g^{\circ H}$. Change variables first to $y=F(x)$ and then to $z=2/y$. The clockwise exterior orientation and the negative differential cancel, giving
$$
 V_H=\frac1{2\pi i}\oint_{\text{large circle, counterclockwise}}
                 e^{P^{\circ H}(z)}\,\frac{dz}{z^2}.
$$
For fixed $H$ the Laurent germ $P^{\circ H}(z)=z+H+O_H(1/z)$ is analytic outside a disk. It agrees with the iterated logarithm branch on the intersection with $\Re z\ge R$, since the iterates there stay in that half-plane. Replace the right portion of a large circle by its vertical chord at $\Re z=R$, oriented upwards; Cauchy's theorem applies on the right cap. The remaining left arc has length $O(r)$ at radius $r$, and its integrand is $O_{H,R}(r^{-2})$ from the Laurent expansion and $\Re z\le R$. Letting $r\to\infty$ proves the exact vertical integral for $V_H$ at every finite height.

For passage to the limit, write $z_j=P^{\circ j}(z)$. The sum of the errors $B_0(z_{j+1})-B_0(z_j)-1$ converges absolutely, with a uniform bound $M\sum_{j\ge0}(R+j/2)^{-2}$. Thus $B_0(z_H)-H$ converges to $\psi(z)$ and differs from $B_0(z)$ by a uniformly bounded quantity. For fixed $z$, the expansion $P(w)=w+1+O(1/|w|)$ as $|w|\to\infty$ and the lower bound on $\Re z_j$ give $z_H=z+H+O_z(\log(H+1))$. Hence $\log z_H-\log H\to0$ in the chosen branch. Moreover, for every $H\ge1$,
$$
 \left|e^{z_H-H}H^{1/3}\right|
  =\left|e^{B_0(z_H)-H}\right|(H/|z_H|)^{1/3}
  \le C_R e^R |z|^{1/3}\quad(\Re z=R),
$$
because $\Re z_H\ge R+H/2$. After division by $|z|^2$ this gives an integrable bound independent of $H$. Dominated convergence yields the displayed formula. Finally the constant in the registered A261280 normalization is $e\sqrt{2\pi}\,C(1)$.
