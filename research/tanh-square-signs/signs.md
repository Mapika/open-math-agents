# Equal consecutive signs in the coefficients of exp(tanh² z)

Define \(a_n=(2n)![z^{2n}]\exp(\tanh^2 z)\) and let \(b_j\), starting with \(b_1=0\), list the indices \(n\ge0\) at which \(a_n,a_{n+1}\) have the same sign. Václav Kotěšovec asked for the limit of \(b_j/j^{3/2}\) in 2022, following a suggestion from Paul D. Hanna. The answer, with a second-order term, is
\[
 b_j=\frac{\sqrt2\,\pi^{5/2}}{3^{9/4}}\,j^{3/2}
         -\frac{\pi}{3\sqrt3}\,j+O(\sqrt j).
\]
The proof has two parts. An exact divisibility property excludes zero coefficients. A pair of complex saddle points gives enough accuracy to count sign changes even when a coefficient lies very close to an oscillatory zero. [Question and initial terms, A354425](https://oeis.org/A354425) · [Coefficient sequence and Kruchinin's exact formula, A009277](https://oeis.org/A009277)

## No zero coefficients

In fact \(v_2(a_n)=n\) for every \(n\). Write \(\kappa_r=r![z^r]\tanh^2 z\). Odd cumulants vanish, \(\kappa_2=2\), and \(\tanh^2 z=1-(\tanh z)'\). Consequently \(|\kappa_{2r}|\) for \(r\ge1\) is the tangent number of index \(2r+1\). From the Bernoulli formula for the coefficient of \(\tan z\),
\[
 |\kappa_{2r}|=\frac{2^{2r+2}(2^{2r+2}-1)}{2r+2}\,|B_{2r+2}|.
\]
Von Staudt–Clausen gives \(v_2(B_{2r+2})=-1\), so \(v_2(\kappa_{2r})=2r-v_2(r+1)>r\) for \(r\ge2\). In the exponential formula for \(a_n\) as a sum over set partitions of \(2n\) labels, each pair partition contributes \(2^n\), and there is an odd number \((2n-1)!!\) of them. Every other nonzero summand contains a larger even block and is divisible by \(2^{n+1}\). This proves the assertion, with the empty partition at zero. [Tangent and Bernoulli formulas, Brent and Zimmermann, §4.7](https://maths-people.anu.edu.au/~brent/pd/mca-0.3.pdf)

## Two saddles

Set \(R=\pi/2,\ A=4/R^2=16/\pi^2\) and
\[
 F(w)=\exp(-\tan^2(R\sqrt w)),\qquad c_n=[w^n]F(w).
\]
The square root introduces no branch point in this even expression. The only singularity of \(F\) on the unit circle is at 1, and \(a_n=(-1)^n(2n)!R^{-2n}c_n\). Thus equal consecutive signs of \(a_n\) are exactly sign changes of \(c_n\).

Write \(S(t)=-\tan^2(R e^{-t/2})\), so
\(S(t)=-A/t^2-A/(2t)+O(1)\) at zero, with a convergent Laurent expansion. Indeed the singular part comes from \(-1/[R(1-e^{-t/2})]^2\). For a real parameter \(s\) tending to infinity, let \(h=s^{-1/3}\), and let \(t_s=h v(h)\) be the critical point satisfying \(s+S'(t_s)=0\) with
\[
 v(0)=v_0=(2A)^{1/3}e^{i\pi/3}.
\]
After multiplying the stationary equation by \(h^3\) it is analytic in \((h,v)\) near \((0,v_0)\), with limiting equation \(1+2A/v^3=0\) and simple root. The implicit-function theorem gives \(v(h)\) analytic there. Put \(D_s=S''(t_s)\); \(h^4D_s\to-6A/v_0^4\), which has argument \(-\pi/3\). Use its square root with positive real part. We claim the following absolute oscillatory estimate at integers \(n\):
\[
 c_n=\sqrt{2/\pi}\,
      \frac{\exp(\Re(n t_n+S(t_n)))}{\sqrt{|D_n|}}\,
      \bigl(\cos\Theta(n)+O(n^{-2/3})\bigr),\qquad
 \Theta(s)=\Im(s t_s+S(t_s))-\tfrac12\arg D_s.                 \tag{1}
\]

For the proof use the circle \(|w|=\exp(-\Re t_n)\). The Cauchy integral is \((2\pi)^{-1}\int_{-\pi}^{\pi}\exp(n(\sigma+iy)+S(\sigma+iy))\,dy\), \(\sigma=\Re t_n\). In scaled coordinates \(y=h u\), the real part of the exponent multiplied by \(h^2\) tends on compact \(u\)-intervals, with two derivatives, to
\[
 f(u)=a+A\frac{u^2-a^2}{(a^2+u^2)^2},\qquad a=\Re v_0>0 .
\]
The only maxima are at \(\pm\sqrt3\,a\); both are strict, with negative second derivative and value \(a+A/(8a^2)>a\). Outside small fixed neighborhoods of these points on a compact interval there is a uniform gap. For \(M h\le |y|\le\delta\), with \(\delta>0\) small, the Laurent expansion bounds \(h^2|S(\sigma+iy)|\le C/M^2+O(h/M)+O(h^2)\). Choose \(M\) large compared with the fixed limiting gap. Away from \(|y|<\delta\), \(S\) remains bounded on the integration lines since there are no further poles there. These off-saddle arcs are exponentially smaller than either saddle contribution. In each saddle neighborhood strict concavity on the scaled real line bounds the absolute integrand divided by its value in modulus at the saddle by \(\exp(-c(y-\Im t_n)^2/h^4)\), using the exact stationarity at the center (and its conjugate).

At the upper saddle set \(y=\Im t_n+h^2 u\). The quadratic exponent is \(-h^4D_n u^2/2\), and the cubic correction is \((i h^2u)^3 S'''(t_n)/6=O(h|u|^3)\). On \(|u|\le h^{-1/12}\) the fourth-order Taylor remainder is \(O(h^2 |u|^4)\), by \(S^{(4)}=O(h^{-6})\) there. Exponentiating and integrating leaves an error \(O(h^2)\) in the scaled Gaussian integral: the linear cubic correction is odd and integrates to zero, while the other terms are bounded by \(C h^2(|u|^4+|u|^6)e^{-c u^2}\) after inclusion of the Gaussian. The rest of the neighborhood has Gaussian-small tails. Thus the upper saddle contributes \(e^{nt_n+S(t_n)}(1+O(h^2))/\sqrt{2\pi D_n}\). Adding its conjugate gives (1). This is an additive error inside the cosine, including in neighborhoods of its zeros. The use of two complex-conjugate saddles for exponential singularities is classical. [Flajolet and Sedgewick, *Analytic Combinatorics*, Chapter VIII](https://algo.inria.fr/flajolet/Publications/book061023.pdf)

## Counting the sign changes

Let \(d=(3\sqrt3/4)(2A)^{1/3}\) and \(d_1=\sqrt3 A/(4(2A)^{1/3})\). Expansion at the stationary point gives
\[
 \Theta(s)=d s^{2/3}+d_1 s^{1/3}+O(1).
\]
Indeed the leading exponent function \(v-A/v^2\) has zero derivative at \(v_0\) and value \(3v_0/2\). Its \(O(h)\) argument shift affects the exponent by \(O(1)\), and the next term, \(-A/(2v_0h)\), supplies \(d_1\). The argument of \(D_s\) stays bounded. Differentiation of the stationary exponent gives exactly \(t_s\). Since \(h^4D_s\) is analytic and nonzero at \(h=0\), differentiation of its argument contributes \(O(s^{-4/3})\). Hence \(\Theta'(s)\sim(\Im v_0)s^{-1/3}>0\).

For large integers the phase advances by order \(n^{-1/3}\) at each step. Estimate (1) fixes the sign of \(c_n\) whenever its phase is farther than \(C n^{-2/3}\) from the nearest zero of the cosine, for a sufficiently large constant \(C\). Each crossing has at most one undecided integer, since the phase advances by much more than this tolerance there. Both signs immediately outside such a crossing are fixed and opposite, and the coefficient at an undecided integer is nonzero. Thus there is exactly one sign change per crossing after a fixed initial range. More formally one may bracket each zero between the successive phase points nearest the two adjacent cosine extrema; monotonicity and the vanishing phase mesh guarantee these brackets exist and are disjoint apart from shared endpoints. All signs away from the one possible ambiguous point agree with the corresponding side of the crossing.

The number of changes up to index \(N\) is consequently \(\Theta(N)/\pi+O(1)\), which also proves infinitude. Inverting gives
\[
 b_j=(\pi/d)^{3/2}j^{3/2}-\frac{3\pi d_1}{2d^2}j+O(\sqrt j).
\]
Substitution of \(A=16/\pi^2\) yields the asserted constants. The fixed indexing conventions for the initial terms can affect the \(O(\sqrt j)\) term.
