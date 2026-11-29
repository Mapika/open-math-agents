# The exact threshold for Kukla’s sum of adjacent roots

For integers \(n\ge1\), let \(a(n)\) be the least nonnegative integer \(k\) such that, for every integer \(m\ge k\),
\[
 m^{1/n}+(m+1)^{1/n}\ \ge\ (2^n m+2^{n-1}-1)^{1/n}.
\]
Then
\[
 \boxed{a(n)=\left\lfloor (1-1/n)2^{n-3}+\tfrac12\right\rfloor.}
\]

Andrzej Kukla introduced the sequence, supplied numerical values and proved a sufficient bound by AM–GM. Somu and Kukla established related floor identities for sums of radicals. Here we determine the least cutoff and verify failure at its predecessor whenever the cutoff is positive. Sequence Machine discovered the same expression empirically on 9 December 2021, matching all 25 listed terms. Its index starts at zero, so its index is one less than the OEIS index here. [Sequence Machine, A340163](https://sequencedb.net/s/A340163). [OEIS A340163](https://oeis.org/A340163) · [Kukla's argument](https://mathoverflow.net/questions/337758) · [Somu and Kukla, Integers 22 (2022), A33](https://math.colgate.edu/~integers/w33/w33.pdf)

## A monotone deficit

Write \(r=1/n\), \(H=m+1/2\), and set
\[
 M=\left(\frac{m^r+(m+1)^r}{2}\right)^n,\qquad D=H-M.
\]
Raising both sides of the proposed inequality to the power \(n\) gives precisely \(D\le 2^{-n}\). For real \(m>0\), put \(u=m^r,v=(m+1)^r\). Then
\[
 M'=\left(\frac{u+v}{2}\right)^{n-1}\frac{u^{1-n}+v^{1-n}}{2}\ge1
\]
by convexity of \(z^{1-n}\) for \(z>0\). Hence \(D\) is nonincreasing, including at zero by continuity. A successful test at the claimed cutoff therefore implies success at all larger integers.

## A uniform two-sided estimate

For \(n\ge7\) and \(t=1/(2H)\le1/2\), define
\[
 A=1-\tfrac12((1-t)^r+(1+t)^r).
\]
In the convergent binomial expansions, odd powers cancel, and every even-degree coefficient of degree at least two is negative before subtraction. For \(j\ge2\),
\[
 |{r\choose j}|=\frac rj\prod_{i=1}^{j-1}(1-r/i)\le r/j.
\]
With \(L=r(1-r)t^2/2\), this gives
\[
 L\le A\le L+\frac{rt^4}{4(1-t^2)}\le L+\frac{rt^4}{3},
 \qquad nA\le\tfrac{7}{12}t^2 .
\]
Since \(0\le A<1\), the first two Taylor bounds for \(1-(1-A)^n\) give
\[
 nA-\binom n2 A^2\le 1-(1-A)^n\le nA .
\]
Now \(M=H(1-A)^n\), and \(\binom n2 A^2\le (7/12)^2 t^4/2\le t^4/3\). It follows that
\[
 \left|D-\frac{1-r}{8H}\right|\le\frac{Ht^4}{3}=\frac1{48H^3}.
\]

## Locating the last failure

Set \(T=(1-1/n)2^{n-3}\), \(k=\lfloor T+1/2\rfloor\). For \(n\ge7\), \(T\) cannot be a half-integer of odd numerator. Otherwise \(n(2j+1)=(n-1)2^{n-2}\) for some integer \(j\). If \(n\) is odd the two sides have different parities. If \(n\) is even then \(2^{n-2}\mid n\), which contradicts \(2^{n-2}>n\).

At \(m=k-1\) and \(m=k\) the values \(H=m+1/2\) therefore fall strictly on opposite sides of \(T\). Both have \(|H-T|\ge1/(2n)\) since \(nT\) and \(2nH\) are integers. Also \(H\ge T-1\ge2^{n-4}\) in both cases. The estimate above yields
\[
 |2^nHD-T|\le \frac{2^n}{48H^2}\le\frac{2^{8-n}}{48}<\frac1{2n} .
\]
The strict inequality follows from \(2^n>32n/3\), true at seven and preserved by incrementing \(n\). Consequently \(2^nHD>H\) at \(k-1\), and \(2^nHD<H\) at \(k\). Positivity of \(H\) now gives the required failure and success.

For \(1\le n\le6\), the candidate cutoffs are \(0,0,1,2,3,7\). The finite integer certificate in check.py verifies the inequality at each and its strict reversal one earlier whenever possible. It encloses each root of \(v\) between adjacent multiples of \(10^{-6}\) by exact integer powering, allowing equality when the endpoint is exact. Monotonicity finishes these cases, including the tie at \(n=4\).
