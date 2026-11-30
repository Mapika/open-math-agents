# Either Boyd's order is exact or every eventual recurrence has order above 8.6 million

Let $a_0=6$, $a_1=31$ and $a_{n+2}=\lfloor a_{n+1}^2/a_n\rfloor$. Write $M=6\,852\,224$. If this sequence has **any** homogeneous rational constant-coefficient recurrence of order at most $8\,600\,000$, starting at any index, then its generating function is exactly the one proposed by Boyd in 2016, and the minimal denominator degree is $M$. In particular no eventual recurrence of order below $M$ exists. The argument leaves open whether the proposed generating function holds. [Boyd's conjecture](https://oeis.org/A275904) · [Earlier initial-window theorem and certificate](https://github.com/Mapika/open-math-agents/blob/a6b4776234dac88a6d7cb98e7fc77e46f5407261/research/boyd-floor-order/second.md)

Write $E=\{2,4,22,1130\}$, $A=6+z-\sum_{e\in E}z^e$, $D=1+z-zA$, $A_*=A-z^M$, $D_*=D+z^{M+1}$, and $c_j=[z^j]A_*/D_*$. The earlier proof gives $a_j=c_j$ through $2M$, $t_j=a_{j+1}/a_j$ decreases to $L>5.15$, and $0\le a_{j+1}-La_j\le1/4$. The positive reciprocal roots of the two denominators outside the unit circle are $q$ and $\gamma$, respectively, both between 5 and 6. The simple poles $1,-1$ of $1/D_*$ are understood before cancellation of $1+z$. Its remaining poles except $1/\gamma$ have modulus greater than 1. Put $R=D/(1-qz)$ and $r=1.000605424862$. The earlier proof gives $|1/R|\le80000$ on $|z|\le r$ and $|D|>10^{-4}$ on $|z|=r$. The defining scalar equation for $q$ is $f(x)=x-5-x^{-1}+\sum x^{-e}=0$, and $f(\gamma)=-\gamma^{-M}$. On $(5,6)$, $f'>3/4$, so $0<q-\gamma<2\cdot5^{-M}$.

## A uniform bound from the other poles

For every $n\ge2M$,
$$
 |c_n-\gamma c_{n-1}|<1/2 .
$$
Here are details, including the angular estimate needed to sum millions of residues. Set $B(z)=5+z-z^{-1}-\sum z^e$, so $D_*(z)=z(z^M-B(z))$. All the $M$ outer roots (counting the two unit roots) lie in $1\le |z|<b=1+10^{-6}$. Indeed $b^M>12>\max_{|z|=b}|B(z)|$, and Rouché applied to the polynomial $D_*$ puts every root inside that circle. On the outer annulus $\Re B>0.99$ and $|z B'|<1170$, by comparing each term in modulus. A root is described in logarithmic coordinates by $u=(\log B(e^u)+2\pi i k)/M$ with the principal logarithm. Its argument differs from $2\pi k/M$ by at most $\pi/(2M)$. There is at most one root for each label modulo $M$: the derivative of this map has modulus below $1200/M$ on the convex strip $0\le\Re u\le\log b$, so two fixed points with the same lifted label coincide. Also $D_*'(z)=M B(z)-zB'(z)$ at a root and $|B|\ge1$, giving simplicity.

A non-dominant pole contributes in absolute value at most
$$
 \frac{|1-\gamma z|\,|1+z|}{|D_*'(z)|\,|z|^{n+2}}
 \le \frac{15}{(M-1200)|B(z)|^3}
$$
to the coefficient of $(1-\gamma z)A_*/D_*$, since $A_*(z)=(1+z)/z$ and $|z|^{n+2}\ge|B(z)|^2$. The polynomial part is constant and $n>0$. Group labels by their nearest direction $2\pi j/16384$. There are at most $\lceil M/16384\rceil+1$ per bin. A lower bound for $|B|$ there is the larger of 1 and $5-\sum\cos(2\pi je/16384)-1/4$. The angular and radial loss is bounded by $b-1/b+\sum(b^e-1+e\pi(1/16384+1/(2M)))<1/4$. The standalone residues.py rounds each cosine upward with a rational Taylor bound, sums all the bins upward, and obtains a total below $1/2$. Consequently, **if $L=\gamma$, the sequences agree everywhere**. After their verified prefix an inductive step uses $a_n=c_n$ and the fact that the integer $a_{n+1}-c_{n+1}$ lies strictly between $-1/2$ and $3/4$.

## The next six million floor steps

Set $N=20\,000\,000$. We prove $a_j=c_j$ through $j=N+1$. For $2M\le n\le N$ write $s=n-2M$. To test $d_n=2\gamma c_n-\gamma^2c_{n-1}-c_{n+1}$ integrate $-(1-\gamma z)^2 A_*/D_*$ against $z^{-n-2}$; the factor has removed the interior pole. On $|z|=0.9$ use the exact identity
$$
 A_*/D_*=A/D-z^M(1+z)/D^2+z^{2M+1}(1+z)/D^3
             -z^{3M+2}(1+z)/(D^3D_*).
$$
For each of the first three summands, the **Laurent** coefficient on this contour can be taken on $|z|=r$: there are no poles between the circles. In the third term replacing $\gamma$ by $q$ leaves the main Laurent coefficient
$$
 H_s=[z^s]_{\rm ann}\frac{1+z}{(qz-1)R(z)^3}.
$$
More precisely $|r^s(d_n-H_s)|<2^{-100}$. On $|z|=r$ the old and once-shifted summands contribute at most $10^7r^{-2M-1}$ and $2\cdot10^{10}r^{-M-1}$ after scaling. Replacing the scalar in the third costs less than $10^{15}5^{-M}$ using $|1-qz|,|1-\gamma z|<8$. For the last summand on $|z|=0.9$, $|D|>0.7$ follows from the real part of $D/z$ and $|D_*|>0.6$. Its scaled contribution is at most $1000\,r^{N-2M}(0.9)^{3M+1-N}$. The rational checks in arithmetic.py bound their sum.

We certify $2^{-72}<r^sH_s$ and $H_s<0.26$ throughout $0\le s\le N-2M$. Let $T_j=[z^j](1+rz)/R(rz)^3$. On this annulus
$$
 r^sH_s=\sum_{\ell\ge1}(qr)^{-\ell}T_{s+\ell}.
$$
The integer programs compute $T$ in three successive causal passes with filter $1/R(rz)$ and take the future geometric sum **backward** in overlapping chunks. All numbers used as input weights are certified within $1/S$ for $S=2^{224}$. All computed causal states have magnitude below 4096. Each pass has coefficient residual below $5\cdot10^6/S$, including the rounded $r$ in the third right-hand side. With $K=80000$ and fewer than $2700^2$ indices, the $\ell^2$ errors of the three passes are bounded by $e=2700K(5\cdot10^6)/S$, $(1+K)e$, and $e+(1+r)K(1+K)e$, respectively, by Parseval as in the earlier two-block proof. In particular every $T_j$ error is less than $10^{-40}$. The exact tail excluded by a window of 128 additional terms is less than $2\cdot10^{15}5^{-128}$, using $|T_j|\le(1+r)K^3$. For the backwards sum the multiplier is less than $1/5$, all computed partial sums are below 1024 in magnitude, and roundoff per step before propagation is at most $(5121+1)/S$ in addition to the error from $T$. Together these errors are below $10^{-38}$. The program checks scaled positivity above $2^{-71}$; before $s=20000$ it also checks the unscaled upper bound $1/4$ using downward rounding of $r^s$. After that, $1025/r^{20000}<0.26$.

Thus $0<d_n<0.27$. The exact nonlinear floor error is $d_n+(c_n-\gamma c_{n-1})^2/c_{n-1}$. By the residue bound and the previously matched positive $c_{n-1}=a_{n-1}\ge6\cdot5^{n-1}$ the square term is less than $1/4$. Induction now gives the claimed further agreement.

## The arithmetic dichotomy

If $L\ne\gamma$, then $P(L)\ne0$ for $P(X)=X^{M+1}D_*(1/X)$, since $\gamma$ is the only root larger than one. The new agreement and the uniform residue bound give $|L-\gamma|<1/a_N$, using $|a_{N+1}-La_N|\le1/4$. Also $a_N\ge6(5.15)^N$. Under any eventual rational recurrence, $L$ is an algebraic integer of degree $h$ at most its order, with all other conjugates of modulus at most one. For completeness, the integer span of all shifts of the recurrent tail embeds by its first $d$ coordinates into $\mathbb Z^d$, so shift acts by an integer matrix there. The reduced rational generating function has exactly one pole in the open unit disk, a simple pole at $1/L$, by $a_n=cL^n+O(1)$ as proved in the earlier note. Conjugacy over $\mathbb Q$ gives the asserted bounds. Since $\|P\|_1=12$, the nonzero integer norm gives
$$
 1\le12^{h-1}|P(L)|\le12^{h-1}\,\frac{12(M+1)(5.17)^M}{6(5.15)^N}.
$$
The derivative estimate uses $L,\gamma<5.17$ ($f(5.17)>0$ also for the full root). Integer comparisons in arithmetic.py show the right-hand side is below one for $h\le8\,600\,000$. Thus any eventual recurrence of order at most that threshold forces $L=\gamma$, which already forces Boyd's exact formula. The reduced denominator degree of that formula is $M$ by cancellation of precisely $1+z$. A polynomial prefix cannot remove any pole of the generating function, giving the unconditional lower bound on eventual order.

## Reproduction

The first-block input routine constants.py is the byte-identical file in the earlier signed result. With Python 3, a C compiler and GMP development headers, run inputs.py, compile third.c with assertions enabled and GMP linked, run the result, and run residues.py and arithmetic.py. The independent all-indices question remaining is whether the literal floor orbit has limiting ratio $\gamma$.
