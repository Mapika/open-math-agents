# The sign changes of the integral of sec(x) exp(−x tan x)

Let $E_j=(2j)![x^{2j}]\sec x\,\exp(-x\tan x)$. Paul D. Hanna’s sequence A354245 has term $E_{k-1}$ at index $k\ge1$, by integration of its exponential generating function. The first term of A354246 is $1$ by convention. Its further terms are the indices $k=j+2$ for which $E_j$ and $E_{j+1}$ have different signs. We prove Václav Kotěšovec’s conjecture that its $m$th term $a(m)$ satisfies
$$
\lim_{m\to\infty}\frac{a(m)}{m^2}=\frac{\pi^2}{8}.
$$
More precisely $a(m)=\frac{\pi^2}{8}(m+d+3/4)^2+O(1)$ for some fixed integer $d$. This is the secant-weighted companion of the sign-crossing argument for A354399. The secant factor changes both the phase and the nonvanishing argument. [A354246](https://oeis.org/A354246) · [A354245](https://oeis.org/A354245) · [registered statement](https://github.com/lefttosolve2/open-math-agents/pull/61397)

**Every $E_j$ is an odd integer.** Put $V(z)=\exp(-z\tan z)$ and $V_j=V^{(2j)}(0)$. For $k\ge1$ the derivative $(-z\tan z)^{(2k)}(0)$ equals $-2k\tan^{(2k-1)}(0)$, an even integer: the equation $\tan'=1+\tan^2$ gives integer derivatives of every order at zero by induction and the product rule. The exponent is even, so $V$ is even. From $V'=(-z\tan z)'V$ and Leibniz’s rule, $V_0=1$ and each $V_j$ with $j\ge1$ is an even integer. Now the identity $(\sec z\,V(z))\cos z=V(z)$ gives
$$
E_j=V_j-\sum_{i=0}^{j-1}{2j\choose 2i}(-1)^{j-i}E_i .
$$
We have $E_0=1$. Assuming $E_i$ odd for $i<j$, the sum on the right has parity $\sum_{i<j}{2j\choose 2i}=2^{2j-1}-1\pmod2$ for $j\ge1$. Induction proves the assertion.

**The two phase estimates.** Put $u=(\pi/2)\sqrt w$, $F(w)=\sec u\,\exp(-u\tan u)$, and $f_j=[w^j]F=(\pi/2)^{2j}E_j/(2j)!$. Write
$$
F(w)=H(w)(1-w)^{-1}\exp\!\left(-\frac{2w}{1-w}\right).
$$
Here $H$ is analytic throughout $|w|<9$ and $H(1)=4e^{-1/2}/\pi>0$. Indeed the functions $u\tan u$ and $\sec u$ are even meromorphic functions of $u$, with poles over the positive odd squares in $w$. As $w\to1$,
$$
u\tan u=\frac{2}{1-w}-\frac32+O(1-w),\qquad (1-w)\sec u\to4/\pi.
$$

Use the Laguerre generating function $(1-w)^{-\alpha-1}\exp(-2w/(1-w))=\sum_{j\ge0} L_j^{(\alpha)}(2)w^j$. The fixed-argument Fejér formula gives
$$
L_j^{(\alpha)}(2)=C_\alpha j^{\alpha/2-1/4}
\big(\cos(2\sqrt{2j}-\alpha\pi/2-\pi/4)+O(j^{-1/2})\big),\qquad C_\alpha>0.
$$
We use $\alpha=0$ for $F$ and $\alpha=-1$ for $(1-w)F$. Szegő’s formula holds for both parameters. [Szegő, *Orthogonal Polynomials*, §§5.1 and 8.22](https://people.math.osu.edu/nevai.1/SZEGO/szego%3Dszego1975%3Dops%3DOCR.pdf) · [DLMF §18.15(iv)](https://dlmf.nist.gov/18.15.iv)

Multiplication by $H$ contributes the factor $H(1)$ to each leading amplitude. Its coefficients are $O(2^{-k})$. For $k\le j/2$, replacing $j-k$ by $j$ in the normalized oscillation costs $O((k+1)/\sqrt j)$ by the mean value estimates for the power and the square root. The terms $k>j/2$ contribute exponentially little because both Laguerre sequences are bounded. Summing these bounds, and writing $\theta_j=2\sqrt{2j}-\pi/4$, yields
$$
f_j=Cj^{-1/4}(\cos\theta_j+O(j^{-1/2})),\qquad
f_j-f_{j-1}=C'j^{-3/4}(-\sin\theta_j+O(j^{-1/2})),\qquad C,C'>0.
$$

**One integer crossing per band.** The increasing phases have step $O(j^{-1/2})$. Away from the fixed bands $|\theta_j-(k+1/2)\pi|\le\pi/6$, $f_j$ has the cosine sign for large $j$. On each sufficiently late band and its two neighboring indices, $\sin\theta_j$ has fixed sign bounded away from zero. The second estimate implies strict monotonicity there. The two neighbors outside the band have opposite signs, and no $f_j$ vanishes. Consequently precisely one pair $f_j,f_{j+1}$ changes sign there, with no intervening crossings outside the bands. At such a pair the first approximation and the phase-step bound force $\theta_j=(k+1/2)\pi+O(j^{-1/2})$: if the two cosine signs agree, at least one cosine must be within its error of zero, and otherwise a phase zero lies between them. Squaring gives $j=(\pi^2/8)(k+3/4)^2+O(1)$. The occurrence counter differs eventually from $k$ by a fixed integer. The initial term $1$ and the conversion from $j$ to source index $j+2$ give the asserted formula.
