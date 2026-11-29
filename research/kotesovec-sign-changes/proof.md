# Sign changes of the even coefficients of exp(x tanh x)

Write $A_n=(2n)![x^{2n}]\exp(x\tanh x)$, and let $a(m)$ be the $m$th index $k\ge0$ for which $A_k$ and $A_{k+1}$ have the same sign, with $m$ starting at one. We prove Václav Kotěšovec’s conjecture
$$
\frac{a(m)}{m^2}\longrightarrow \frac{\pi^2}{8}.
$$
More precisely, there is a fixed integer $d$ such that $a(m)=\frac{\pi^2}{8}(m+d+1/4)^2+O(1)$. [A354399](https://oeis.org/A354399) · [A009273](https://oeis.org/A009273) · [registered statement](https://github.com/lefttosolve2/open-math-agents/pull/62087)

**No coefficient vanishes.** Let $K(z)=z\tanh z$ and $c_{2k}=K^{(2k)}(0)$. Then $c_2=2$ and $c_4=-8$. For $k\ge3$ put $m=2k-1$. The formal identity
$$
\tanh z=\sum_{j\ge1}(-1)^{j-1}2^{-j}(e^{2z}-1)^j
$$
gives its $m$th derivative at zero as $\sum_{j=1}^m (-1)^{j-1}2^{m-j}j!\,{m\brace j}$, with ordinary Stirling numbers of the second kind. By Legendre’s formula each summand is divisible by $2^{m-s_2(j)}$, where $s_2$ counts binary ones. For $j\le 2k-1<2^k-1$ one has $s_2(j)\le k-1$, so $c_{2k}=2k(\tanh z)^{(2k-1)}(0)$ is divisible by $2^{k+1}$. Differentiating $e^K$ gives the integer recurrence
$$
A_n=\sum_{k=1}^n {2n-1\choose 2k-1}c_{2k}A_{n-k},\quad A_0=1.
$$
The $k=1$ term equals $2(2n-1)A_{n-1}$, while all $k\ge2$ terms are divisible by $2^{n+1}$ under induction. Hence $A_n/2^n$ is always an odd integer.

**A Laguerre singularity.** Set $u=(\pi/2)\sqrt w$ and $F(w)=\exp(-u\tan u)=\sum f_n w^n$. As an even meromorphic function of $u$, the exponent is single-valued in $w$, with poles at the positive odd squares. The substitution $z=iu$ gives
$$
f_n=(-1)^n(\pi/2)^{2n}A_n/(2n)!.
$$
Thus the desired indices are exactly the strict sign changes of $f_n$. Define
$$
H(w)=\exp\!\left(-u\tan u+\frac{2w}{1-w}\right).
$$
This is analytic in $|w|<9$. Indeed $u\tan u=\sqrt w/(1-\sqrt w)+O(1-w)=2/(1-w)-3/2+O(1-w)$ at $w=1$, so $H(1)=e^{-1/2}$.

The classical Laguerre generating function and the fixed-argument Fejér asymptotic give, for $\alpha=-1,-2$,
$$
[w^n](1-w)^{-\alpha-1}\exp\!\left(-\frac{2w}{1-w}\right)
=L_n^{(\alpha)}(2)
=C_\alpha n^{\alpha/2-1/4}
\left(\cos(2\sqrt{2n}-\alpha\pi/2-\pi/4)+O(n^{-1/2})\right),
$$
where $C_\alpha=e\,2^{-\alpha/2-1/4}/\sqrt\pi>0$. Szegő’s version applies to arbitrary fixed real $\alpha$. [Szegő, *Orthogonal Polynomials*, §§5.1 and 8.22](https://people.math.osu.edu/nevai.1/SZEGO/szego%3Dszego1975%3Dops%3DOCR.pdf) · [Laguerre asymptotics, DLMF §18.15(iv)](https://dlmf.nist.gov/18.15.iv)

Multiplying by $H$ multiplies each leading amplitude by $H(1)$ and preserves the displayed absolute error inside parentheses. To see this, write $H=\sum h_j w^j$, so $h_j=O(2^{-j})$. In the convolution, terms $j>n/2$ are exponentially small because the Laguerre sequence is bounded. For $j\le n/2$, replacing the amplitude $(n-j)^{\alpha/2-1/4}$ by $n^{\alpha/2-1/4}$ costs relative error $O(j/n)$, and replacing the shifted phase by its value at $n$ costs $O(j/\sqrt n)$ by the Lipschitz bound for cosine. These errors are summable against $|h_j|$. In particular, for $\theta_n=2\sqrt{2n}+\pi/4$ and positive constants $c,c'$,
$$
f_n=c n^{-3/4}(\cos\theta_n+O(n^{-1/2})),\qquad
f_n-f_{n-1}=c'n^{-5/4}(-\sin\theta_n+O(n^{-1/2})).
$$
The second estimate comes from multiplying $F$ by $1-w$, so no subtraction of uncontrolled error terms is involved.

**Counting the crossings.** The phase is strictly increasing, unbounded, and has consecutive spacing $O(n^{-1/2})$. Around every sufficiently large phase zero $z_k=(k+1/2)\pi$, use the band $|\theta_n-z_k|\le\pi/6$. Outside all these bands the sign of $f_n$ agrees with that of cosine. Over each band and its two neighboring indices, $\sin\theta_n$ keeps its sign and stays bounded away from zero. The second estimate makes $f_n$ strictly monotone there. The nearest outside indices on opposite sides have opposite signs and the first estimate applies there. Since $f_n\ne0$, exactly one consecutive pair changes sign in traversing this band. No other changes occur once the phase spacings are smaller than the band width.

If this change occurs between $n$ and $n+1$, the two coefficient estimates for $f_n,f_{n+1}$ and the phase spacing imply $|\theta_n-z_k|=O(n^{-1/2})$: at least one of the two cosine values is within its error of zero unless the cosine itself changes sign between them, and the two values differ by $O(n^{-1/2})$. On squaring the phase relation this gives $n=(\pi^2/8)(k+1/4)^2+O(1)$. Every sufficiently large $k$ occurs exactly once in increasing order, hence $k=m+d$ for all sufficiently large occurrence indices $m$ and one fixed integer $d$. This proves the result.
