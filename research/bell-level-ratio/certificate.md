# A rational certificate for the diagonal higher Bell constant

The constant in Kotěšovec’s proposed equivalent for A261280 satisfies
$$
7.7889863 < c < 7.7889865.
$$
Use the preceding common-cutoff proof of the positive constant and its [inverse-iterate integral](inversion.md). The latter expresses $c=e\sqrt{2\pi}C(1)$ using $z=37+it$ and $B_0(z)=z+(\log z)/3$:
$$
 C(1)=\frac1{2\pi}\int_{\mathbb R} e^{\psi(z)}z^{-2}\,dt,
 \qquad
 \psi(z)=\lim_{j\to\infty}\{B_0(P^{\circ j}(z))-j\},
 \qquad P(z)=2/\log(1+2/z).
$$
Here and below logarithms on the positive real axis are real. The verification uses only a finite polynomial approximation to a parabolic coordinate. Fatou coordinates and their formal expansions are classical; the finite defect bound below supplies the numerical accuracy at the required contour. [Dudko–Sauzin](https://arxiv.org/abs/1307.8093) · [Registered conjecture](https://github.com/lefttosolve2/open-math-agents/pull/76084)

## A uniform error on the contour

Put $u=1/z$, $Q(u)=\log(1+2u)/(2u)$, $p(u)=uQ(u)=1/P(z)$ and
$$
 d(u)=\frac{Q(u)^{-1}-1}{u}-1,\qquad
 \epsilon(u)=d(u)-\tfrac13\log Q(u),\qquad E(u)=e^{\epsilon(u)}.
$$
These functions are analytic on a neighborhood of $|u|\le 1/5$, using their limiting values at zero. Indeed $Q=\sum_{j\ge0}(-2u)^j/(j+1)$ gives $|Q-1|\le1/3$. Thus $|Q^{-1}-1|\le1/2$ and $|\log Q|\le\log(3/2)$. On $|u|=1/5$ this gives $|d|\le7/2$, $|\epsilon|<4$; also $d(0)=0$ and $\epsilon(0)=\epsilon'(0)=0$. By applying the maximum principle after division by the appropriate power of $u$, for $|z|\ge37$ we have
$$
 |d(1/z)|\le{35\over2|z|}<\tfrac12,\qquad
 |\epsilon(1/z)|\le{100\over |z|^2}.
$$
Hence on $\Re z\ge37$, $\Re P(z)\ge\Re z+1/2$ and $B_0(P(z))-B_0(z)-1=\epsilon(1/z)$. The logarithm identity holds on the positive real axis and hence on the half-plane by analytic continuation. This verifies both hypotheses of the inverse-iterate integral.

Choose the polynomial $A(u)=\sum_{j=0}^{36}a_ju^j$, $a_0=1$, to make $D(u)=E(u)A(p(u))-A(u)$ vanish through degree 37. For $1\le j\le36$ the new basis term $E(u)p(u)^j-u^j$ starts with $-ju^{j+1}$, since $p(u)=u-u^2+O(u^3)$ and $E(u)=1+O(u^2)$. This determines rational $a_j$ successively. The accompanying [exact-arithmetic verifier](verify.py) constructs them, recomposes both sides independently and checks $\sum_j|a_j|(4/15)^j<2$. Since $|p(u)|\le4/15$ on $|u|\le1/5$, we have $|D|<2(e^4+1)<114$ there. The order of vanishing gives
$$
 |D(u)|\le114(5|u|)^{38}.
$$

Let $R=37$, $z_j=P^{\circ j}(z)$ and $V(z)=e^{\psi(z)-B_0(z)}$. The definition gives $V(z)=E(1/z)V(P(z))$ and $V(z_j)\to1$, since the remaining tail of $\sum_i\epsilon(1/z_i)$ tends to zero. Each partial product of the multipliers has modulus at most $\exp(100(R^{-2}+2/R))<e^6$ by the integral test and $\Re z_j\ge R+j/2$. Iterating the defect identity for $V(z)-A(1/z)$, with $A(1/z_j)\to1$, proves
$$
 |V(z)-A(1/z)|\le 114e^6(5/R)^{38}(1+2R/37).
$$
Here the last factor bounds $\sum_{j\ge0}(1+j/(2R))^{-38}$.

For $s>1$ Fourier inversion for $x^{s-1}e^{-Rx}\mathbf1_{x>0}/\Gamma(s)$ at $x=1$ gives $(2\pi)^{-1}\int_{\mathbb R}e^{R+it}(R+it)^{-s}dt=1/\Gamma(s)$. The integral is absolutely convergent. Replacing $V$ by $A$ therefore gives the approximation
$$
 c_0=e\sqrt{2\pi}\sum_{j=0}^{36}\frac{a_j}{\Gamma(5/3+j)}.
$$
In the integrated error, $(2\pi)^{-1}\int |R+it|^{-5/3}dt\le (5/(2\pi))R^{-2/3}<1$, by splitting at $|t|=R$. Thus
$$
 |c-c_0|<9\cdot3^{43}\cdot114\,(5/37)^{38}(1+74/37)<10^{-9},
$$
where $e\sqrt{2\pi}<9$ and $e<3$.

## Checking the gamma factor by rational arithmetic

Write $b=5/3$, $(b)_j=\prod_{i=0}^{j-1}(b+i)$, $S=(b)_{100}\sum_{j=0}^{36}a_j/(b)_j$ and $x=b+100$. The certificate verifies $S>0$. The positive-real Stirling formula gives $\log\Gamma(x)=(x-1/2)\log x-x+\tfrac12\log(2\pi)+r$, with
$$
 \frac1{12x}-\frac1{360x^3}<r<\frac1{12x}.
$$
See [NIST DLMF §5.11(ii)](https://dlmf.nist.gov/5.11.ii). Consequently $c_0^6=S^6x^{3-6x}\exp(6(x+1-r))$, where the power of the rational number $x$ is an integer. For either rational endpoint of $r$, divide the exponential’s argument by 1024 to place it between zero and one. Sum the exponential through degree 39 and add twice the degree-40 term for an upper bound, round outwards on a rational grid and raise both sides to the 1024th power. Exact rational comparisons then give $7.78898631<c_0<7.78898649$. Together with the defect estimate this proves the claimed enclosure.
