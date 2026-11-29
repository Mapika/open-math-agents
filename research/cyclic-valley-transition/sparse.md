# Relative asymptotics for sparse cyclic valleys

Write \(m=n-1\), let \(1\le k\le\lfloor n/2\rfloor\) and let \(T(n,k)\) be the number of permutations of \(n\) distinct labels with \(k\) strict cyclic valleys. Define
\[
R=\frac{T(n,k)}{n\,2^{n-2k}k^m},\qquad
x=\frac mk,\quad q=e^{-x},\quad A=m+2,\quad B=m+2-2k,\quad
G(s)=A\log(1-e^{-s})-B\log(1+e^{-s}).
\]
Use analytic logarithms given by their power series on \(\Re s>0\).
Assume \(m\to\infty\) and \(x\to\infty\). These are the only growth assumptions for the relative estimate. Put \(\Phi(s)=ks-m\log s+G(s)\), with the principal logarithm. There is a unique real zero \(r\) of \(\Phi'\) in \([x-1,x+1]\) for sufficiently large \(m\). Then
\[
 R=(1+o(1))\,
 \frac{\sqrt m}{r\sqrt{\Phi''(r)}}\,
 \exp\{\Phi(r)-kx+m\log x\}.                                      \tag{1}
\]
In particular, throughout \(me^{-x}\to\infty\) in these sparse columns,
\[
 \log R\sim -2m e^{-x}.
\]
A second transition takes place on comparing \(R\) with the explicit first approximation \(e^{G(x)}=(1-q)^A/(1+q)^B\). If \(m x^2e^{-2x}\to\lambda\in[0,\infty)\), then
\[
 \frac{R}{e^{G(x)}}\longrightarrow e^{-2\lambda}.
\]
If \(m x^2e^{-2x}\to\infty\), the logarithm of this quotient is asymptotic to \(-2m x^2e^{-2x}\). For example, at \(x=\tfrac12\log m+\log\log m+c+o(1)\) the quotient tends to \(\exp(-e^{-2c}/2)\). Formula (1) retains relative accuracy beyond this second transition.

## Exact integral

The [finite enumeration](valleys.md) uses Howroyd's circular rooting identity and Stembridge's peak polynomial transform. For \(d_\ell=[z^\ell](1+z)^A/(1-z)^B\), it gives
\(R=\sum_{\ell<k}(-1)^\ell d_\ell(1-\ell/k)^m\).
Here and below \(\ell\ge0\). For every \(a>0\),
\[
 R=\frac{m!}{2\pi k^m}\int_{-\infty}^{\infty}
 \frac{\exp(k(a+iy)+G(a+iy))}{(a+iy)^{m+1}}\,dy.                \tag{2}
\]
Indeed the Fourier transform of \(v\mapsto {\bf1}_{v>0}v^m e^{-av}/m!\), with kernel \(e^{-iyv}\), is \((a+iy)^{-m-1}\). Fourier inversion applies since both functions are integrable for \(m\ge1\), and the first function is continuous at zero. Evaluating at \(v=k-\ell\) proves (2) term by term. Interchange follows from \(\sum_\ell d_\ell e^{-a\ell}<\infty\). The cutoff at \(k\) is exact, even when the absolute sum of the terms dwarfs the answer.

## The relative estimate

Uniformly on every vertical line with \(a\in[x-1,x+1]\), the power series for the logarithms gives \(|G^{(j)}(a+iy)|\le C_j m q\) for \(0\le j\le3\). In fact its coefficients in \(e^{-s}\) are bounded by \((A+B)/j\) at positive degree \(j\). Since \(x^2 q\to0\), \(\Phi''(a)=(m/x^2)(1+o(1))>0\) on that interval. At \(x\), \(\Phi'(x)=G'(x)>0\) and is \(O(mq)\). The mean value theorem gives the unique zero with \(r-x=O(x^2 q)=o(1)\). Set \(D=\Phi''(r)\sim m/r^2\).

On the line through \(r\) the modulus of the exponential in (2), after taking out its value at \(r\), satisfies
\[
 \exp(\Re(\Phi(r+iy)-\Phi(r)))
 \le (1+y^2/r^2)^{-m/2}\exp(C m q\min(y^2,1)).
\]
For the minimum here use the bound on \(G\) and the bound on \(G''\), since the first-order term is imaginary. On \(|y|\le r\), \(\log(1+y^2/r^2)\ge y^2/(2r^2)\), so the right side is at most \(\exp(-my^2/(8r^2))\) for large \(m\). For \(|y|>r\), set \(v=|y|/r\), bound \(1+v^2\ge2v\), and use \(|r/(r+iy)|\le1\); this tail integral including that last factor is \(O(r e^{Cmq}2^{-m/2}/(m/2-1))=o(r/\sqrt m)\).

For \(y=u/\sqrt D\) with \(u\) fixed the Taylor expansion of \(\Phi(r+iy)-\Phi(r)\) has zero linear term, quadratic term \(-u^2/2\) and remainder
\(O_u((m/r^3+m q)D^{-3/2})=O_u((1+r^3q)/\sqrt m)=o(1)\).
Also \(r/(r+iy)\to1\). The Gaussian bound and the preceding tail estimate therefore give \(\int_{\mathbb R}\exp(\Phi(r+iy)-\Phi(r))\,r/(r+iy)\,dy\sim\sqrt{2\pi/D}\). Substituting into (2) and applying Stirling's formula gives (1), including its prefactor.

## Where the second correction becomes visible

On the segment from \(r\) to \(x\), \(\Phi''(a)=(m/x^2)(1+o(1))\) uniformly. Consequently \(x-r=(x^2/m)G'(x)(1+o(1))\). Taylor expansion around the stationary point gives
\[
 \Phi(r)-\Phi(x)=-\frac{x^2}{2m}G'(x)^2(1+o(1)).
\]
Now \(G'(x)=Aq/(1-q)+Bq/(1+q)\sim 2mq\), since \(k/m\to0\); also \(G(x)\sim-2mq\). The prefactor in (1) tends to one. Thus
\[
 \log R=G(x)-2mx^2q^2(1+o(1))+o(1).
\]
These bounds prove all three limiting claims. In particular the first logarithmic equivalent uses \(x^2q\to0\); it applies even to sequences for which \(R\) is smaller than every negative power of \(m\).

## Prior results

André's 1895 count and Howroyd's identification with ordinary interior peaks give the finite statistics used here. Canfield and Wilf obtained subcritical asymptotics for linear permutations with a prescribed number of alternating runs. The earlier moving-column result gave an absolute error and the first transition for the circular count; [simondev-yt-bot's Lean submission](https://github.com/lefttosolve2/open-math-agents/pull/100545) treats the registered fixed-\(k\) limit. The estimate above treats relative error for all \(k=o(m)\). [André](https://doi.org/10.24033/bsmf.519) · [Canfield and Wilf](https://arxiv.org/abs/math/0609704) · [OEIS A263789](https://oeis.org/A263789)
