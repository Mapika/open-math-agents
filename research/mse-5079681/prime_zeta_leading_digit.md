# The first decimal digit of the prime zeta function

For every integer \(n\ge10\), the three positive numbers \(P(n)=\sum_p p^{-n}\), \(\zeta(n)-1\) and \(5^n\) have the same first significant decimal digit. This proves the two conjectures posed by Marco Ripà. GH from MO gave the eventual dominant-term argument. Derfellios proposed separating every upper digit boundary with a logarithm bound in the original discussion. The effective cutoff and the finite verification remained open in those discussions. The calculation below treats each possible first-digit boundary and includes the exponents down to ten. [Original question](https://math.stackexchange.com/q/5079681) · [Asymptotic argument](https://mathoverflow.net/a/497296) · [Prime-zeta entry](https://oeis.org/A385431) · [Ordinary-zeta entry](https://oeis.org/A385495)

## The next decimal boundary

Let \(s=2^{-n}\) and let \(D\) be the next first-digit boundary strictly above it. Write \(D=d10^{-k}\) with \(d\in\{2,\ldots,10\}\), allowing \(d=10\) when the first digit of \(s\) is 9. We have \(s<D\le2s\), and \(1\le k\le n\) for \(n\ge10\). Indeed \(D<1\), and \(10^k<d2^n\le 10\,2^n\le10^n\) when \(n\ge2\). Define \(\Lambda=D/s-1>0\). The integral bound for the decreasing summand gives
\[
0<P(n)-s\le\zeta(n)-1-s\le 3^{-n}+\int_3^{\infty}x^{-n}\,dx
=3^{-n}\frac{n+2}{n-1}.
\]
It therefore suffices to prove \(\Lambda>\frac{n+2}{n-1}(2/3)^n\). Then both zeta values lie in \([s,D)\), and multiplication of \(s\) by \(10^n\) gives \(5^n\) with the same leading digit.

## Exponents from \(10^{16}\) onward

Use the real-field case of Theorem 9.4 of Bugeaud, Mignotte and Siksek, their explicit version of Matveev’s theorem. For the three rational bases \(2,d,10\) and exponents \(n,1,-k\) it applies to \(\Lambda=2^nd10^{-k}-1\ne0\), with field degree one, exponent bound \(n\) and each modified logarithmic height at most 3. The theorem gives \(\log\Lambda>-10^{13}(1+\log n)\), since \(1.4\cdot30^6\cdot3^{4.5}\cdot 3^3<10^{13}\). This version requires no multiplicative independence of the bases. [Theorem 9.4 and its hypotheses, pp. 988–989](https://samirsiksek.github.io/siksek.github.io/papers/fibannalsfinal.pdf#page=16)

For \(n\ge N=10^{16}\), the inequality \(n/3>1+10^{13}(1+\log n)\) holds at \(N\) because \(\log 10<3\), and the difference increases thereafter by differentiation. As \(\log(3/2)>1/3\) and \(\log 2<1\), this proves \(\Lambda>2(2/3)^n\).

## Exponents from 128 to \(10^{16}\)

Write \(\alpha=\log_{10}2\), \(Q=1876500469327782617\), \(H=564882928145201079\), and let \(\|x\|\) be distance to the nearest integer. The accompanying [exact rational certificate](prime_zeta_leading_digit.py) verifies
\[
\gcd(Q,H)=1,\quad |Q\alpha-H|<10^{-18},\qquad
\|Q\log_{10}d\|>1/5\quad(d=3,6,7,9).
\]
For reproducibility it bounds \(\log v\) by the first 400 terms of \(2\sum_{j\ge0}t^{2j+1}/(2j+1)\), \(t=(v-1)/(v+1)\). The remaining positive tail is at most \(2t^{801}/[801(1-t^2)]\). Dividing the resulting positive intervals gives rigorous rational bounds for the base-ten logarithms.

Put \(E=n\alpha+\log_{10}d-k=\log_{10}(1+\Lambda)>0\). If \(d\in\{3,6,7,9\}\), then
\[
 Q E\ge \|Q\log_{10}d\|-n|Q\alpha-H|>1/10
\]
by the triangle inequality and \(n\le10^{16}\). For \(d\in\{2,4,5,8,10\}\), write \(\log_{10}d=b+j\alpha\) with integral \(b\) and \(-1\le j\le3\). Since \(0<n+j<Q\) and \(H\) is coprime to \(Q\), the integer \((n+j)H+(b-k)Q\) is nonzero. Thus \(QE\ge1-(n+3)|Q\alpha-H|>1/10\) here too. In either case \(\Lambda=10^E-1>E>1/(10Q)>2(2/3)^{128}\), where the last inequality is an integer comparison in the certificate. Monotonicity concludes the whole range.

## Exponents 10 through 127

For each such \(n\), put \(U=5^n\). If its decimal expansion has length \(L\) and first digit \(a\), then \(V=(a+1)10^{L-1}\) is its next boundary and \(\Lambda=(V-U)/U\). The certificate checks the following integer inequality at all 118 exponents:
\[
3^n(n-1)(V-U)>2^n(n+2)U.
\]
This completes the proof for every integer \(n\ge10\). All finite checks use only integers and rational arithmetic.


## An elementary digit-boundary estimate at 125/128

For n≥5000 put s=2^(−n) and let D=d·10^(−k) be the next decimal first-digit boundary above s, with 2≤d≤10. Then s<D≤2s and k≤n/2, because 10^k<10·2^n and 10·2^n≤10^(n/2) in this range. Also 2^(n−k)≤5^k since d≥2, so 3(n−k)≤7k. Choose h the largest positive integer congruent to 3 mod 4 with 7h≤n−k. Write h=2m+1, m odd, u=n−k−7h (0≤u≤27), T=d·2^u and I=5^(k−3h). Then m≥100, n≥10h, T≤10·2^27, and T>I(125/128)^h. The relative gap Λ is T/[I(125/128)^h]−1.

Define the integer
S(a,b)=Σ_{j=0}^m choose(m+j,m) choose(2m−j,m) a^(m−j)b^j.
Symmetry exchanges a and b. For 0≤a,b≤128, S(a,b)≤(m+1)1024^m, since the two binomial upper indices sum to 3m. S(a,b)>0 when both inputs are positive. Set P=S(−3,125), Q=S(3,128), R=S(128,125). The identity
125^h Q−128^h P=3^h R
follows from integrating [x(x−3)(128−x)]^m on [0,128], split at 3. Indeed S(a,b)=H·∫_0^1 [t(1−t)(a(1−t)+bt)]^m dt with H=(3m+1)!/(m!)^3. Expand the last linear factor by the binomial theorem and use the integer beta integral. Linear substitutions on [0,3],[3,128],[0,128] give −3^h R, 125^h Q, 128^h P respectively after multiplying by H. This is the polynomial integral construction of Beukers and Bennett specialized to the three integer knots 0,3,128.

Put x=(125/128)^h. Because P<xQ and T>Ix, TQ−IP is a strictly positive integer. Also
I(xQ−P)<(10·2^27)(128/125)^h(3/128)^h (m+1)1024^m < 2^32(m+1)(3/5)^m.
Here 1024(3/125)^2=9216/15625<3/5. This bound is below 1/2 for m≥100, as seen at 100 and by multiplying successive terms by (3/5)(m+2)/(m+1)<1. Thus T−Ix>1/(2Q), hence Λ>1/(2TQ). Finally 4TQ<(3/2)^n, since n≥20m+10 and (3/2)^20>3000, whereas 4TQ≤ 4·10·2^27(m+1)1024^m. The inequality holds already at m=100 and continues by induction. It follows that Λ>2(2/3)^n.

For n=10,...,4999 an integer calculation suffices: if V=(firstDigit(5^n)+1)10^(digits(5^n)−1) is the next boundary, verify (n−1)3^n(V−5^n)>(n+2)2^n5^n. For every n≥10, the ordinary zeta tail beyond 2^(−n) is at most (1+3/(n−1))3^(−n) by the decreasing-function integral bound. The prime sum lies between 2^(−n) and the ordinary sum with the same tail. The stated estimates keep each below D; multiplication of 2^(−n) by 10^n gives 5^n. This treats all nine upper digit boundaries, including the change of decade.

Source problem https://math.stackexchange.com/q/5079681. The approximation construction is due to Beukers and appears in Bennett, Fractional parts of powers of rational numbers (1993), §2, https://personal.math.ubc.ca/~bennett/Be-Camb-1993.pdf. This specialization requires only integer polynomial coefficients and elementary estimates; comparison with the nearest integer for unrestricted powers of 5/4 is unnecessary.

The 4,990 finite comparisons can be reproduced directly.

```python
for n in range(10, 5000):
    u = 5**n
    digits = str(u)
    v = (int(digits[0]) + 1) * 10**(len(digits) - 1)
    assert (n - 1) * 3**n * (v - u) > (n + 2) * 2**n * u
```
