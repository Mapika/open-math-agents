# Kimberling’s sharp last occurrences under GRH

Assuming the generalized Riemann hypothesis for the Dedekind zeta functions of biquadratic fields $\mathbf Q(i,\sqrt d)$ with $d>1$ squarefree, the last zero of A393710 is $1722$ and the last one is $1482$. This conditional conclusion uses the [unconditional finite verification through $2^{40}$](range.md). The growth $a(n)=n^{1/2+o(1)}$ is unconditional. [Kimberling’s original conjectures](https://oeis.org/A393710)

It suffices to prove $a(n)\ge2$ whenever $n>2^{40}$. Recall that a nonzero square $n$ modulo an odd prime $p$ with $2p^2\le n$ produces two triples, by using its two distinct roots $x\in[1,p-1]$ and setting $y=p$, $z=(n-x^2)/p$. For $n=t^2$, every $t/3<y<t/2$ gives a triple with $x=t-2y$ because $0<x<y$, $x^2\equiv n\pmod y$ and $2y^2<n$. There are at least two such integers $y$ in the required range of $t$.

For nonsquare $n$ write $n=d t^2$ with $d>1$ squarefree. The compositum $L=\mathbf Q(\sqrt d,i)$ has degree four, and
$$
|\Delta_L|\le 256d^2 .
$$
Indeed the integral basis candidates $1,\sqrt d,i,i\sqrt d$ span an order whose discriminant is the product of the squared discriminants of the two quadratic orders, $(4d)^2(-4)^2$. The field discriminant divides the discriminant of this order.

Apply the explicit conditional Chebotarev theorem of Bach and Sorenson to the identity element and to complex conjugation in $\operatorname{Gal}(L/\mathbf Q)$. These two distinct elements each fix $\sqrt d$. This yields **two distinct** unramified rational primes $p,q$ at which $d$ is a nonzero quadratic residue. They are odd since 2 ramifies in $\mathbf Q(i)$. Each is at most
$$
(4\log|\Delta_L|+2.5\,[L:\mathbf Q]+5)^2\le H(n)^2,
\qquad H(n)=4\log(256n^2)+15 .
$$
The cited theorem uses the extended Riemann hypothesis for the Dedekind zeta function of $L$, and is applied with base field $\mathbf Q$. [Bach–Sorenson, Theorem 5.1](https://doi.org/10.1090/S0025-5718-96-00763-6) · [Thorner–Zaman, formula (1-4)](https://msp.org/ant/2017/11-5/ant-v11-n5-p04-s.pdf)

For $n_0=2^{40}$, $H(n_0)<367$ and $2\cdot367^4<n_0$. The ratio $H(n)n^{-1/4}$ decreases from $n_0$ onwards since $8-H(n)/4<0$. Thus $2p^2,2q^2<n$ throughout the required range.

If either prime does not divide $t$, it also sees $n=d t^2$ as a nonzero square and gives the two desired triples. Suppose both divide $t$, with $p<q$. Then $n\ge d p^2q^2>2p^4$. Set $y=p^2$. Both $x=p$ and $x=2p$ lie strictly between 0 and $y$ and satisfy $x^2\equiv n\pmod y$. The inequality $2y^2<n$ gives $z>y$ for both choices. This proves the conditional assertion, including all square factors of $n$.
