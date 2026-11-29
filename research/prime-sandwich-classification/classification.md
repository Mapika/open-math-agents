# Reducible quadratic polynomials for prime sandwiches

David James Sycamore asks whether infinitely many primes stay composite-wrapped: for every positive number of ones prefixed and suffixed to the prime, the resulting integer must be composite. For a prime center \(p\) of \(d\ge3\) decimal digits, put \(D=10^d\). Define
\[
F_p(X)=DX^2+(9p+1-D)X-1.
\]
If \(W_k(p)\) is the integer obtained by attaching \(k\) ones to each side, expansion of the repunits gives \(9W_k(p)=F_p(10^k)\).

**Classification.** The polynomial \(F_p\) is reducible over the rationals precisely when
\[
 p=10^d/8-1 \quad\text{or}\quad p=10^{d-1}+1 .
\]
In each case \(W_k(p)\) is composite for every \(k\ge1\). In particular, infinitude of the exponents in [A296029](https://oeis.org/A296029) would imply Sycamore's conjecture.

**Necessity.** The constant coefficient is −1, so the integer polynomial is primitive. By Gauss's lemma, rational reducibility gives an integer linear factorization. The constant coefficients have opposite signs and absolute value one. The product of leading coefficients is positive. By swapping the factors and negating both if necessary, write \(F_p=(aX+1)(bX-1)\) with integers \(a,b>0\). Comparing coefficients gives
\[
 ab=D,\qquad (a+1)(b-1)=9p .
\]
In particular \(b>1\). If \(p\mid a+1\), division of the product equation by \(p\) shows that \(b-1\mid9\). Thus \(b=2,4,10\). The first two values give respectively \(p=(D/2+1)/9\) and \(p=(D/4+1)/3\), each strictly below \(D/10\) for \(D\ge1000\). This contradicts the assumed digit length. The choice \(b=10\) gives \(p=D/10+1\).

If \(p\nmid a+1\), then \(p\mid b-1\) and \(a+1\mid9\), so \(a=2\) or \(8\). The case \(a=2\) gives \(3p=b-1\) and \(2b=10^d\equiv1\pmod3\), whereas \(b\equiv1\pmod3\) would give \(2b\equiv2\). Thus \(a=8\) and \(p=D/8-1\).

**Sufficiency and integer factors.** Put \(X=10^k\), so \(X\equiv1\pmod9\) and \(X\ge10\). For \(p=D/8-1\) the integer itself is
\[
 W_k(p)=\frac{8X+1}{9}\left(\frac D8 X-1\right).
\]
For \(p=D/10+1\) the factorization is
\[
 W_k(p)=\left(\frac D{10}X+1\right)\frac{10X-1}{9}.
\]
All four factors displayed in these products are integers greater than one. The corresponding polynomial identities also prove rational reducibility. Different exponents in A296029 give different prime centers with the stipulated decimal length.

**Scope and earlier work.** Havermann had already identified 1249 as a permanent composite center in 2019, alongside 2, 11, 37 and 101. Thomas’s earlier sequence lists the exponents of the first family and supplies, among others, the primes 1249, 1249999 and 12499999. Wu’s A272232 comments include integer-center factorizations and imply the second family. Here the additional conclusion is exhaustiveness for reducibility of this quadratic for prime centers of at least three digits. Other mechanisms, such as covering congruences, can prove compositeness even for an irreducible polynomial. The infinitude of either set of prime centers in the displayed classification remains unproved here. [Sycamore](https://oeis.org/A306861) · [Havermann’s table](https://gladhoboexpress.blogspot.com/2019/05/prime-sandwiches-made-with-one-derbread.html) · [Wu’s comments](https://oeis.org/A272232)
