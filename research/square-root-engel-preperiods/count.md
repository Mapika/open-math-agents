# Counting the square roots with least preperiod two

Let $B(X)$ count the positive nonsquares $k\le X$ whose Blazys (reciprocal Engel) continued fraction has least preperiod two. Then
$$
 B(X)=\frac{1}{2\pi^2}\sqrt X(\log X)^2+O(\sqrt X\log X).
$$
Sykora conjectured that such radicands are unbounded. The count for square roots with a longer periodic prelude remains unknown. [Sykora, p. 10](http://ebyte.it/stan/2013_BlazysExpansions.pdf) · [Two-leading-digit criterion](two.md)

In the interval $m^2<k<(m+1)^2$, the criterion counts exactly the divisors $d\mid2m^2$ with $d\le2m$. Since $2m^2$ is never a square, pairing its divisors shows that this equals $\tau(2m^2)/2$ plus the number with $\sqrt2m<d\le2m$. In the latter range put $d=gu$, $m=gv$ with $g=\gcd(d,m)$. Then $(u,v)=1$, $\sqrt2v<u\le2v$ and $u\mid 2g$. For each $u,v$, at most $2M/(uv)$ choices of $g$ give $m\le M$. In particular $v\le\sqrt{2M}$ whenever there is a choice. On summing, the contribution of the middle range through $M$ is
$$
 O\!\left(M\sum_{v\le\sqrt{2M}}\frac1v
                   \sum_{\sqrt2v<u\le2v}\frac1u\right)=O(M\log(2M)).
$$

For completeness, let $d_3(n)$ be the number of ordered factorizations $n=abc$ into three positive integers. Summing $\lfloor y/(ab)\rfloor$ first over $b$ and then over $a$ shows that
$$
 \sum_{n\le y}d_3(n)=\tfrac12 y(\log y)^2+O(y\log(2y))\quad (y\ge1).
$$
Indeed, removing the floors costs $O(y\log(2y))$; harmonic summation leaves $y\sum_{a\le y}(\log(y/a)+O(1))/a$, and comparison with the integral of $\log(y/t)/t$ gives the stated leading term.

For $\Re s>1$ the prime-power divisor counts give
$$
 \sum_{m\ge1}\frac{\tau(2m^2)}{m^s}
  = \zeta(s)^3 H(s),\qquad H(s)=\frac{2}{(1+2^{-s})\zeta(2s)} .
$$
Indeed, at an odd prime the local coefficients are $2j+1$ at power $p^j$. At $2$ they are $2j+2$, including $2$ at $j=0$. Write $H(s)=\sum h(l)/l^s$. The reciprocal-zeta Möbius series and the geometric series for $(1+2^{-s})^{-1}$ show $\sum |h(l)|/l^{3/4}<\infty$. Convolving the preceding triple-divisor estimate at $M/l$, replacing $\log(M/l)^2$ by $\log^2 M$ for $l\le M$ costs $O(M\log(2M))$ since $\sum |h(l)|\log(2l)/l<\infty$. The omitted $l>M$ in the leading coefficient cost $O(M^{3/4}\log^2(2M))$. Thus
$$
 \sum_{m\le M}\tau(2m^2)
 = \tfrac12 H(1)M\log^2 M+O(M\log(2M))
 = \frac4{\pi^2}M\log^2 M+O(M\log(2M)).
$$
Finally put $M=\lfloor\sqrt X\rfloor$. Truncating the last square interval changes the count by at most $2M$. The paired half of the divisor sum and $\log M=\tfrac12\log X+O(1/M)$ give the formula.
