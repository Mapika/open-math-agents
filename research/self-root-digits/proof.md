# Integers that reproduce their own root's digits

**Theorem.** In each block of positive integers with \(n+1\) decimal digits, for \(n\ge0\), there is exactly one integer \(m\) with
\[
 m=\lfloor 10^n m^{1/m}\rfloor .
\]
Its value equals both \(10^n+\lfloor n\log 10\rfloor\) and \(\lfloor 10^n 10^{n/10^n}\rfloor\). The logarithm is natural. This proves the two formulas recorded by Alaa A. Nasr and David A. Corneth in [OEIS A334168](https://oeis.org/A334168). The lower bound on the distance of a rational from a logarithm used below is the existing theorem of Yuri Nesterenko and Michel Waldschmidt, in Waldschmidt's explicit formulation.

## The floor comparison

Set \(t=10^n\), \(L=\log t\), and \(f(x)=t\exp((\log x)/x)\). For \(n\ge1\), the function decreases on the whole block since \(t\ge10>e\). Thus at most one integer satisfies \(m\le f(m)<m+1\). Write \(b=\lfloor L\rfloor\). The candidate \(m=t+b\) belongs to that block since \(0\le b\le L<t\).

For every \(x\in[t,t+b]\),
\[
 t+L-L^2/t\;\le\; f(x)\;\le\; t+L+L^2/t.
\]
Indeed \(f(x)\ge t+tL/(t+b)\ge t+L-Lb/t\). For the upper bound use \(f(x)\le f(t)=t\exp(L/t)\) and \(e^y\le1+y+y^2\) on \([0,1]\), which follows from the exponential series. Both endpoints \(x=t+b\) and \(x=t\) consequently give floor \(t+b\) whenever the distance of \(L\) to the nearest integer exceeds \(L^2/t\).

## Separation for all indices

Write \(\lambda=\log 10\), so \(2<\lambda<3\). We establish \(\|n\lambda\|>9n^2/10^n\) for \(n\ge2\), where the double bars denote distance to the nearest integer.

For \(n\ge10^9\), take an integer \(j\) nearest to \(n\lambda\). Apply [Waldschmidt, equation (2), pp. 715–716](https://publi.math.unideb.hu/paper/613/download/10_5486_PMD_2000_2324.pdf) with \(\alpha=10,\ \beta=j/n,\ D=1,\ h_1=3,\ h_2=\log(4n)\). The rational height of \(j/n\) is at most \(\log(4n)\), including after reduction, and the conditions on both height parameters hold. The result gives
\[
 |n\lambda-j|\ge n(4n)^{-6000000}>n e^{-n}>9n^2/10^n .
\]
For the middle inequality, \(\log(4n)/n\) decreases on this range and \(\log(4\cdot10^9)<24\), so \(6000000\log(4n)<n\). For the last inequality use \(\log10>2\) and \(e^n>9n\).

For \(16\le n<10^9\), take the reduced fraction
\[
 P/Q=217994583277/94673844602 .
\]
The accompanying rational certificate verifies \(|Q\lambda-P|<1/(2\cdot10^9)\). Since \(0<n<Q\), for every integer \(j\) the integer \(nP-jQ\) is nonzero. Hence
\[
 |n\lambda-j|\ge (1-n|Q\lambda-P|)/Q>1/(2Q)>9n^2/10^n .
\]
The last comparison is certified at 16 and \(n^2/10^n\) decreases thereafter. The certificate encloses \(\lambda\) using the positive series for \(2\operatorname{atanh}(9/11)\) with a geometric tail bound. The same interval directly proves the stated separation for every \(2\le n\le15\).

For \(n=1\), the integer comparisons \(12^{12}\le12\cdot10^{12}<13^{12}\) and \(12^{10}\le10^{11}<13^{10}\) give both floors equal to 12. For \(n=0\), the only one-digit solution is 1 since \(m^{1/m}<m\) for every \(m\ge2\); the second formula also gives 1. Ordering the disjoint decimal blocks gives the requested sequence with offset one.

In [the registered natural-number predicate](https://github.com/lefttosolve2/open-math-agents/pull/71817), zero fails the first inequality since zero to the zeroth power is one. For positive m, raising both sides of each floor inequality to the positive integer power m preserves both comparisons and gives exactly the registered predicate.
