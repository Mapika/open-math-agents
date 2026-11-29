# An inner-circle proof of the logarithmic transfer in A393880

Let \(R>1\) and let \(g(z)=\sum_{n\ge0}c_nz^n\) on the open unit disk. Suppose \(g\) is holomorphic on \(\{|z|<R\}\setminus[1,\infty)\), and on that open set suppose
\[
  g(z)(1-z)L(z)^2\longrightarrow K,\qquad L(z)=1-\log(1-z),
\]
as \(z\to1\), with the principal logarithm. The numbers \(K,c_n\) can be complex. Then \(c_n\log^2(n+1)\to K\). This is the pole-exponent-one instance of Flajolet and Odlyzko's logarithmic singularity analysis. Here the proof uses Cauchy estimates only on disks and on circles centered at zero. [Flajolet–Odlyzko, 1990](https://doi.org/10.1137/0403019).

Set \(H(z)=(1-z)L(z)^2g(z)\). Uniformly for \(|z|<1\) as \(z\to1\), writing \(w=1-z\), we have \(wH'(z)\to0\). Indeed \(\Re w>0\), so the distance of \(z\) to the cut is exactly \(|w|\). The closed disk of radius \(|w|/2\) about \(z\) is inside the cut domain if \(|w|\) is sufficiently small, and each point on it lies within \(3|w|/2\) of 1. Cauchy's derivative bound for \(H-K\) on that disk gives the assertion. Differentiating and using \(\Re L=1-\log|w|\to+\infty\) now gives
\[
   w^2L^2g'(z)= wH'(z)+(1-2/L)H(z)\longrightarrow K.
\]
In particular, on the open unit disk \(|g'(z)|\le C/|w|^2\). For small \(|w|\) this follows from the limit, and on the complement it follows from compactness of \(\{|z|\le1, |1-z|\ge\delta\}\) inside the original open domain.

For \(n\ge2\), put \(\lambda=\log n\), \(r=e^{-1/n}\), \(z=r e^{i\theta}\) for \(-\pi\le\theta\le\pi\). The identity \(|1-z|^2=(1-r)^2+4r\sin^2(\theta/2)\) gives absolute constants \(0<c<C\) such that
\[
   c(n^{-1}+|\theta|)\le |1-z|\le C(n^{-1}+|\theta|).
\]
Cauchy's formula for the coefficient of degree \(n-1\) of \(g'(z)-K/(\lambda^2(1-z)^2)\) yields
\[
   |\lambda^2c_n-K| \le \frac{r^{1-n}}{2\pi n}
    \int_{-\pi}^\pi \left|\lambda^2g'(z)-\frac K{(1-z)^2}\right|\,d\theta .
\]
Here \(r^{1-n}\le e\); no coefficient of \(g'\) was shifted across the constant term.

Fix \(T\ge1\). On \(|\theta|\le T/n\), \(|1-z|n\) is bounded above and bounded away from zero with constants depending only on \(T\). Thus \(L(z)=\lambda+O_T(1)\), including the bounded imaginary part, and \(\lambda^2(1-z)^2g'(z)\to K\) uniformly on this arc. The integral here divided by \(n\) is \(o_T(1)\), because \(n^{-1}\int |1-z|^{-2}\,d\theta=O(1)\).

For \(T/n\le|\theta|\le n^{-1/2}\), one has \(\Re L(z)\ge\frac12\lambda-O(1)\), so the derivative limit bounds the integrand by \(C'|1-z|^{-2}\) with a constant independent of \(T,n\) for all sufficiently large \(n\). The integral on this arc divided by \(n\) is at most \(C''/T\). Finally, for \(n^{-1/2}\le|\theta|\le\pi\) the global derivative bound makes the integral divided by \(n\) at most \(O(\lambda^2/\sqrt n)\). Taking the limsup and then \(T\to\infty\) proves \(\lambda^2c_n\to K\). Since \(\log(n+1)/\log n\to1\), this proves the asserted normalization, also for \(K=0\).
