# The distribution of the greatest common divisor of an integer and its prime-factor sum

Write \(A(n)=\sum_{p^e\parallel n}ep\), including \(A(1)=0\). Let \(G(n)=\gcd(n,A(n))\). For each fixed positive integer \(h\),
\[
\lim_{x\to\infty}\frac1x\#\{n\le x:G(n)=h\}
=\frac{1}{\zeta(2)h^2}.
\]
Consequently, the increasing sequence of integers \(n\ge2\) with \(G(n)=1\) has its \(j\)-th term asymptotic to \(\pi^2j/6\), as Charles R. Greathouse IV conjectured in 2016. [OEIS A082300](https://oeis.org/A082300) · [Upstream declaration](https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/12049)

## Fixed common divisors

Goldfeld proved that \(A(m)\) is uniformly distributed modulo each fixed integer \(d\ge2\). Since \(A(dm)=A(d)+A(m)\) holds even if \(d\) and \(m\) share a prime, \(d\mid G(n)\) holds exactly when \(n=dm\) and \(A(m)\equiv-A(d)\pmod d\). Hence for each fixed \(d\ge1\),
\[
\#\{n\le x:d\mid G(n)\}=x/d^2+o_d(x).
\tag{1}
\]
The case \(d=1\) follows by counting all positive integers. [D. Goldfeld, *On an additive prime divisor function of Alladi and Erdős*](https://arxiv.org/abs/1605.09044)

## Large common prime divisors

Let \(E(x,z)\) count the positive integers \(n\le x\) for which some prime \(q>z\) divides \(G(n)\). We prove
\[
\lim_{z\to\infty}\limsup_{x\to\infty}E(x,z)/x=0.
\tag{2}
\]
Throughout, implied constants are absolute unless indicated. Take \(0<\delta<1/2\) fixed, put \(y=x^\delta\) and \(H=\sqrt y\).

First remove all integers with no prime divisor greater than \(y\). Those up to \(\sqrt x\) contribute at most \(\sqrt x\). For the rest, \(\log n>\tfrac12\log x\), and their entire \(\log n\) is counted by the prime powers with base at most \(y\). Their number is at most
\[
\frac{2}{\log x}\sum_{p\le y}(\log p)\sum_{j\ge1}\left\lfloor\frac{x}{p^j}\right\rfloor
\le \frac{2x}{\log x}\sum_{p\le y}\frac{\log p}{p-1}
\ll \frac{x\log(2y)}{\log x}.
\]
The last bound follows from Chebyshev's \(\sum_{p\le t}\log p\ll t\) by partial summation. Thus the upper density lost at this step is \(O(\delta)\).

For each remaining integer write \(n=mP\) where \(P\) is its largest prime divisor. Then \(P>y\), \(m\le x/y\) and \(A(n)=A(m)+P\). The case \(m=1\) contributes \(\pi(x)=o(x)\). If \(m\ge2\), then \(0<A(m)\le m\): adding two integers at least two never exceeds their product, and induction applies to the prime factors. If the large common prime is \(P\), then \(P\mid A(m)\); for each \(m\) there are at most \(\log x/\log y=1/\delta\) such primes. These pairs contribute at most \(x/(\delta y)=o_\delta(x)\).

Every other large common prime \(q\) divides \(m\), and \(P\equiv-A(m)\pmod q\). Overcount by dropping the condition that \(P\) be largest.

* For \(z<q\le H\), the class is coprime to \(q\) whenever a prime \(P>y\) in it exists: a prime in the zero class would equal \(q\le H<y\). With \(T=x/m\ge y\), Brun–Titchmarsh bounds the number of possible \(P\) for this fixed \(m,q\) by
  \[
  \frac{2T}{(q-1)\log(T/q)}
  \le\frac{4x}{\delta m(q-1)\log x}.
  \]
  Using \(\sum_{m\le x/y,\ q\mid m}1/m\le(1+\log x)/q\), the total is
  \[
  \ll \frac{x}{\delta}\sum_{q>z}\frac1{q(q-1)}
  \ll \frac{x}{\delta z}\qquad(z\ge2).
  \]
  Here the sum over primes can be enlarged to all integers and telescoped. [Montgomery and Vaughan, *The large sieve*](https://doi.org/10.1112/S0025579300004708)

* For \(q>H\), simply count integers in the class up to \(x/m\), obtaining at most \(x/(mq)+1\). The first terms, summed over \(q\mid m\), contribute at most
  \[
  x(1+\log x)\sum_{q>H}q^{-2}\ll x(1+\log x)/H=o_\delta(x).
  \]
  The unit errors total at most \((x/y)\log_2 x=o_\delta(x)\), since each \(m\le x/y\) has at most \(\log_2 x\) distinct prime divisors.

We have bounded the limsup in (2) by \(C\delta+C/(\delta z)\). First take \(z\to\infty\), then \(\delta\downarrow0\), proving (2).

## The density and its inverse

Write \(D_z=\prod_{p\le z}p\). The condition \(h\mid G(n)\), \(\gcd(G(n)/h,D_z)=1\) has limiting density
\[
\sum_{d\mid D_z}\mu(d)/(hd)^2
=h^{-2}\prod_{p\le z}(1-p^{-2})
\]
by finite inclusion–exclusion and (1). This includes every \(n\) with \(G(n)=h\). Each excess integer has a prime \(q>z\) dividing \(G(n)/h\) and hence \(G(n)\), so its count is at most \(E(x,z)\). Applying (2) and Euler's product at 2 proves the asserted distribution.

For the official zero-based enumeration \(a_j\), let \(C(t)=\#\{2\le n\le t:G(n)=1\}\). Positive density implies \(a_j\to\infty\), and \(C(a_j)=j+1\). Therefore \((j+1)/a_j\to1/\zeta(2)=6/\pi^2\), which gives the required asymptotic under either indexing convention.
