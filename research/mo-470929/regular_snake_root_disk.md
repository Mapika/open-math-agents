# Every sufficiently long regular snake violates the corrected Ehrhart root disk

Let $n\ge1$, let $w$ be an alternating snake word of length $n-1$ (the initial symbol $\epsilon$ is not counted), and write $L_n(t)$ for the Ehrhart polynomial of its order polytope. The corrected disk from Conjecture 5.1(2) of Lee, Vindas-Meléndez and Wang has center $-(n+3)/2$ and radius $(n+1)/2$. Theorem 2.9 identifies the symmetry line and the $n+2$ consecutive roots $-1,\ldots,-n-2$. We take one copy of each of these roots out of the degree $2n+2$ polynomial. For a remaining root $t$, put $u=2t+n+3$ and write $u_1,\ldots,u_n$ for these centered roots, with multiplicity. [Published source](https://doi.org/10.1016/j.disc.2026.115072)

**Theorem.** The mean power sums of the $n$ remaining roots satisfy
$$
\lim_{n\to\infty}\frac1n\sum_{i=1}^n\left(\frac{u_i}{n+1}\right)^6=\frac{631}7-63\sqrt2>1,\qquad
\lim_{n\to\infty}\frac1n\sum_{i=1}^n\left(\frac{u_i}{n+1}\right)^8=\frac{5551}9-\frac{1315}3\sqrt2<-3 .
$$
Consequently the largest root radius divided by the proposed radius has lower limit at least $(1315\sqrt2/3-5551/9)^{1/8}>1.15$. In particular **every sufficiently long regular snake** violates the corrected disk.

Zeng's withdrawn preprint, dated 4 September 2026, had already reported finite counterexamples at word lengths 9 and 10. Its withdrawn SSRN entry gives no download; its originally deposited abstract describes exact Rouché and Routh certificates. The asymptotic theorem here uses the published Delannoy formula independently of those finite claims. [SSRN withdrawal](https://papers.ssrn.com/sol3/papers.cfm?abstract_id=7407318) · [Original DOI metadata](https://api.crossref.org/works/10.2139/ssrn.7407318)

## The full polynomial as an average of translates

Put $d=2n+2$. Theorem 4.8 of the source gives the Ehrhart numerator
$h_n(z)=\sum_{i=0}^n D(n-i,i)z^i$, with $D$ the Delannoy numbers. Their step recurrence yields
$$
h_0=1,\quad h_1=1+z,\quad h_n=(1+z)h_{n-1}+zh_{n-2}\qquad (n\ge2).
$$
Indeed these are the coefficient rows of $(1-(1+z)y-zy^2)^{-1}$. Define a random variable $Y$ that takes the value $n-2i$ with probability $[z^i]h_n(z)/h_n(1)$. Its distribution is symmetric. For $Q_d(u)=\prod_{j=1}^d(u+2j-d-1)$, the monic polynomial in the centered variable with all the Ehrhart roots is
$$
P_n(u)=\frac{2^dd!}{h_n(1)}L_n\!\left(\frac{u-n-3}{2}\right)=\mathbb E\,Q_d(u+Y).
$$
This follows by substituting in $L_n(t)=\sum_i[z^i]h_n(z)\binom{t+d-i}{d}$ term by term. The removed trivial roots in the centered variable are the roots of $Q_{n+2}$.

## The first eight cumulants

Writing $M_n(z)=\mathbb E e^{zY}$, the numerator of $M_n$ is $e^{nz}h_n(e^{-2z})$. By the two-term recurrence its characteristic roots are $\lambda_\pm=\cosh z\pm\sqrt{1+\cosh^2z}$ and the numerator is $(\lambda_+^{n+1}-\lambda_-^{n+1})/(\lambda_+-\lambda_-)$. Near zero choose the analytic branches with $\lambda_+(0)=1+\sqrt2$. At zero, $|\lambda_-/\lambda_+|=(\sqrt2-1)^2<1$. Thus, on some fixed closed disk about zero, the ratio has absolute value at most a constant $q<1$. Up to an additive constant and an analytic error whose derivatives at zero through order eight are $O(q^n)$ by Cauchy's formula, the cumulant generating function is
$$
\log M_n(z)=(n+1)\operatorname{arsinh}(\cosh z)-\tfrac12\log(1+\cosh^2z).
$$
The error is $\log(1-(\lambda_-/\lambda_+)^{n+1})$ after normalization at zero. Odd cumulants vanish. Differentiating gives the following polynomial approximations $K_j$ to the even cumulants, each with exponentially small error. Set $N=n+1$.
$$
K_2=N/\sqrt2-\tfrac12,\quad K_4=-N\sqrt2/4-\tfrac12,\quad
K_6=-11N\sqrt2/8+7,\quad K_8=491N\sqrt2/16-53.
$$

## Newton sums

We include a finite arithmetic recipe for the constants. All operations below through degree eight are polynomial operations in $n$ over $\mathbb Q(\sqrt2)$. Put $K_j=0$ for odd $j$. Write $T_j(s)=\sum_{m=1}^s(2m-s-1)^j$. These are the root power sums of $Q_s$. The polynomial approximations to the moments $m_j$ of $Y$ and the coefficients $q_j=[u^{d-j}]Q_d(u)$ are given by $m_0=q_0=1$ and
$$
m_j=\sum_{i=1}^j\binom{j-1}{i-1}K_i m_{j-i},\qquad
q_j=-\frac1j\sum_{i=1}^j T_i(d)q_{j-i}.
$$
The first formula follows by differentiating $M_n'=M_n(\log M_n)'$, the second by Newton's identities. The coefficients of the translated average and its full root power sums are correspondingly
$$
b_j=\sum_{i=0}^j q_i\binom{d-i}{j-i}m_{j-i},\qquad
s_j=-jb_j-\sum_{i=1}^{j-1}s_i b_{j-i}.
$$
The first formula expands $Q_d(u+Y)$, and the second uses Newton's identities again. At any fixed $j\le8$ the errors introduced by using $K_i$ are bounded by a polynomial in $n$ times $q^n$, because only finitely many sums and products occur. Accordingly the residual $j$th power sum equals $s_j-T_j(n+2)$ with an error tending to zero.

Here are the degrees and leading terms after substituting the four cumulants in the displayed recurrences. Integer-power sums used in $T_j(s)$ may equivalently be obtained by summing the binomial expansion of $(2m-s-1)^j$.

| $j$ | degree in $n$ of $s_j-T_j(n+2)$ | coefficient of $n^{j+1}$ |
|---|---:|---:|
| 2 | 3 | $7/3-2\sqrt2$ |
| 4 | 5 | $71/5-10\sqrt2$ |
| 6 | 7 | $631/7-63\sqrt2$ |
| 8 | 9 | $5551/9-1315\sqrt2/3$ |

Dividing by $n(n+1)^j$ gives the limits asserted above. The triangle inequality bounds each absolute mean power sum by the corresponding power of $\max_i|u_i|/(n+1)$. The eighth limit is approximately $-3.11916706$, and the two displayed strict comparisons also follow by squaring the positive rational bounds for $\sqrt2$. This proves the radius conclusion.

[Exact symbolic verification and finite Delannoy checks](regular_snake_root_disk.py)
