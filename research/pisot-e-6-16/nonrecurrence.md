# The Pisot sequence E(6,16) has no eventual linear recurrence

Let \(a_0=6,\ a_1=16\), and round \(a_{n+1}^2/a_n\) to the nearest integer, rounding ties upwards, to obtain \(a_{n+2}\). No tail of this sequence satisfies a homogeneous linear recurrence with rational coefficients. This answers the conjecture recorded in [OEIS A010915](https://oeis.org/A010915).

Cantor and Galyean investigated this example. Boyd described the nearby pseudo-Pisot root of \(x^5-3x^4+x^3-x-1\) and reported that he had been unable to exclude Pisot recurrence for this sequence. The two methods used below are his Schur search and backward Salem extension. The certificate computes them on the *actual* rounded sequence, and does not test a proposed characteristic polynomial. [Boyd, §§3–5](https://www.numdam.org/item/AST_1979__61__35_0.pdf) · [Boyd’s correction to an earlier inequality](https://doi.org/10.4064/aa-48-2-191-195) · [Ekhad–Sloane–Zeilberger on testing particular recurrences](https://arxiv.org/abs/1609.05570)

## Enclosing the limit

Write \(r_n=a_{n+1}/a_n\). Rounding gives \(|r_{i+1}-r_i|\le 1/(2a_{i+1})\). By induction all ratios exceed \(5/2\): assuming this lower bound through the earlier steps, the accumulated loss from \(r_0=8/3\) is at most \( (1/12)\sum_{j\ge0}(2/5)^j=5/36<1/6\). The ratios therefore converge to a limit \(L\) and the same geometric sum gives \(|r_n-L|\le 5/(6a_n)\). Thus \(|a_{n+1}-La_n|\le5/6\). Summing after division by \(L^{n+1}\) gives \(a_n=A L^n+O(1)\), with uniform error at most \(5/[6(L-1)]<1\) and \(A>0\).

In particular \(2.699<L<2.700\). The verifier iterates the exact integer recurrence until the smaller of two adjacent terms has at least 256 bits, then encloses the displayed quotient with its rigorous error. Under an eventual rational recurrence the generating function is rational, and Flor’s theorem for recurrent Pisot sequences puts \(L\) in the Pisot or Salem set.

## The Pisot alternative

If \(L\) were Pisot, let \(P\) be its monic integral minimal polynomial, \(P^*(x)=x^{\deg P}P(1/x)\), and put \(U=\pm P/P^*\), choosing \(u_0=U(0)>0\). Its Taylor coefficients \(u_n\) are integers. If \(P\) shared a root with its reciprocal, its roots would occur in reciprocal pairs, forcing degree two and integer trace \(L+1/L\in(3,4)\), an impossibility. Consequently \(U\ne1\). The function \(f=(1-Lx)U/(L-x)\) is analytic on the closed unit disk and has modulus one on its boundary. Its real Taylor coefficients satisfy \(Lc_n=u_n-Lu_{n-1}+c_{n-1}\) with both initial negative-index coefficients zero.

For reproducibility, here is the interval recursion implemented in the companion [verify.py](verify.py). The Schur transform replaces a disk-bounded real Taylor function \(F\) by \((F-g)/(x(1-gF))\), where \(g=F(0)\), for \(|g|<1\). Schwarz’s lemma makes the new function disk-bounded. After \(n\) parameters let \(p,q\) be the numerator and denominator rows of the finite fraction obtained on setting its last free tail equal to zero, with coefficients in ascending order. Starting with the first parameter the rows are \([g],[1]\). Each further inverse substitution appends zero to each old row and adds \(g x\) times the reversal of the opposite old row, using its full stored length. Multiplying the Möbius matrices \(\bigl(\begin{smallmatrix}x&g\\gx&1\end{smallmatrix}\bigr)\) shows that the determinant is \(x^n R\), where \(R=\prod_{j<n}(1-g_j^2)\), and that the coefficient of degree \(n\) of the original function is \(m+Rg_n\). Here \(m=-\sum_{j=1}^{n-1}q_jc_{n-j}\), since \(p,q\) have degree at most \(n-1\), \(q_0=1\); initially \(m=0,R=1\).

Thus every next integer \(u_n\) lies in the interval centered at \(L(u_{n-1}+m)-c_{n-1}\) with radius \(LR\). The sole exceptional prefix \(u_0=1,u_1=0\) has first Schur derivative at equality, with second parameter \(-1\). Schwarz equality forces \(f=(1/L-x)/(1-x/L)\) and \(U=1\), already excluded. Every other surviving interval is tested for strict inclusion in \((-1,1)\) before descent. The 224-bit outward-rounded calculation traverses 34,820 prefixes, including the empty prefix. One remains at depth 50 and none at depth 51.

## The Salem alternative

Put \(D_n(s)=s_{n+2}-2Ls_{n+1}+L^2s_n\) and \(B_n(s)=D_n(s)-LD_{n+1}(s)\). For the sequence itself,
\[
D_n(a)=a_{n+2}-a_{n+1}^2/a_n+a_n(r_n-L)^2.
\]
Hence \(-1/2\le D_n(a)\le1/2+25/(36a_n)\) and \(\limsup|D_n(a)|\le1/2\).

In the Salem case Boyd’s extension supplies integers \(t_j\) for all \(j\in\mathbb Z\), agreeing with our sequence eventually, of the form \(A'L^j+C L^{-j}+\sum b_z z^j\) with finitely many \(|z|=1\). Indeed the minimal tail annihilator has the Salem factor and only additional cyclotomic factors: rational integrality of the tail and bounded error exclude other expanding modes and repeated unit modes. The constant coefficient has absolute value one, yielding the integer backward extension. The unit sum in \(D_j(t)\) has modulus at most \(1/2\) for every integer \(j\) by simultaneous recurrence of the finitely many unit rotations and decay of \(L^{-n}\) on the positive tail. The operator \(B\) additionally annihilates \(L^{-j}\); it follows that \(|B_j(t)|\le (1+L)/2\) at every integer.

Agreement propagates backwards to zero. If the next three terms agree, \(L^2|a_j-t_j|=|B_j(a)-B_j(t)|\le(1+L)(1+25/216)<L^2\), using \(a_j\ge6\) and the ratio enclosure above. Integer equality follows. In particular the first three values of \(t\) are \(6,16,43\). With \(z=t_{-1}\), the stencil becomes
\[
|L^2z+16-12L-L(43-32L+6L^2)|\le(1+L)/2.
\]
The expression inside the absolute value increases with \(z\); the exact enclosure makes it strictly less than the negative endpoint for \(z=2\) and strictly greater than the positive endpoint for \(z=3\). No integer passes. Together the two exclusions prove the assertion for a recurrence of arbitrary order and arbitrary onset.
