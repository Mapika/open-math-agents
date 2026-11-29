# The residue distribution of the arithmetic derivative

Let \(D\) be the arithmetic derivative. Thus \(D(p)=1\) for primes and \(D(mn)=mD(n)+nD(m)\). For each positive integer \(q\), the natural density of the integers \(n\) with \(q\mid D(n)\) is
\[
 \Delta(q)=\frac1q\prod_{p^k\parallel q}
 \left(1+(1-1/p)\left\lfloor k/p\right\rfloor\right).
\]
The density of the integers satisfying both \((n,q)=1\) and \(q\mid D(n)\) is \(\varphi(q)/q^2\). In particular, the three ordinary-integer questions posed by Antti Karttunen in 2024 have the respective answers \(1/5,4/25,2/9\). The same argument gives the probability of every residue class of the derivative. [A369967](https://oeis.org/A369967) · [A369968](https://oeis.org/A369968) · [A369658](https://oeis.org/A369658)

Barbeau obtained the case \(q=4\), including its two contributions \(1/8+1/4\), in 1961. He also used complete additivity of \(D(n)/n\) to compute its average order. Karttunen anticipated the natural geometric distribution of the \(p\)-adic valuation among inputs coprime to \(p\). Taking \(q=p^k\) in the unit-conditioned assertion proves that prediction for each \(k\). [Barbeau, §§3–4](https://doi.org/10.4153/CMB-1961-013-0) · [Karttunen's valuation prediction](https://oeis.org/A368916)

## Distribution on units

Assume \(q\ge2\). On integers \(w\) coprime to \(q\), put \(L(w)=D(w)w^{-1}\pmod q\). The pair \((w\bmod q,L(w))\) is equidistributed, conditional on \((w,q)=1\), in
\((\mathbb Z/q\mathbb Z)^\times\times\mathbb Z/q\mathbb Z\).
Indeed \(L\) is completely additive by the product rule. For a character \(\chi\) of the unit group and an additive frequency \(a\bmod q\), extend
\[
 f(w)=\chi(w)\exp(2\pi i a L(w)/q)
\]
by zero on nonunits. This gives a completely multiplicative function with finite image. When \(a=0\), direct summation over periods gives mean zero for nonprincipal \(\chi\) and mean \(\varphi(q)/q\) for the principal character.

For \(a\ne0\), Halász's theorem gives mean zero once
\[
 \sum_{p}\frac{1-\Re(f(p)p^{-it})}{p}=\infty
\]
for every real \(t\). For \(t=0\), primes \(p\equiv1\pmod q\) all satisfy \(f(p)=\exp(2\pi i a/q)\ne1\), and their reciprocals have divergent sum. For \(t\ne0\), take a common multiple \(h\) of the orders of the nonzero values of \(f\). For every prime outside \(q\), \(z=f(p)p^{-it}\) has modulus one, and \(1-\Re(z^h)\le h^2(1-\Re z)\). Here \(z^h=p^{-iht}\). For each fixed \(v\ne0\), \(\sum_p (1-\cos(v\log p))/p\) diverges: on the intervals
\[
 \exp((2\pi j+\pi/2)/|v|)\le p\le
 \exp((2\pi j+3\pi/2)/|v|),
\]
the cosine is nonpositive. The prime number theorem gives \(\gg_v 1/j\) for the reciprocal-prime sum on each interval, by counting the primes and dividing by the upper endpoint. This proves the required divergence. Character orthogonality now gives density \(1/q^2\) for each unit residue and each prescribed value of \(L(w)\). [Halász's mean-value theorem, Granville–Harper–Soundararajan](https://doi.org/10.1112/S0010437X18007522)

## Prime-power factors

Write uniquely \(n=sw\), where all primes of \(s\) divide \(q\) and \((w,q)=1\). Conditional on any fixed \(s\), the two residues \(w,L(w)\) retain the joint law above, since \(w\) runs up to \(X/s\) when \(n\le X\). The density of this stratum is \(\varphi(q)/(q s)\). These weights factor into independent geometric laws \(\Pr(v_p(n)=v)=(1-1/p)p^{-v}\) for \(p\mid q\). Passing from finitely many strata to all of them is valid because inputs with some \(v_p(n)\ge V\) have upper density at most \(\sum_{p\mid q}p^{-V}\).

Fix \(p^k\parallel q\) and condition on \(s=p^v b\), where \(p\nmid b\). The product rule gives
\[
 D(n)=w\bigl(D(s)+sL(w)\bigr)\pmod q.
\]
For \(v=0\), the probability of divisibility by \(p^k\) is \(p^{-k}\). For \(v>0\), division by \(p^{v-1}bw\) in the local congruence leaves
\[
 v+p\bigl(L(w)+D(b)/b\bigr)
     \equiv0\pmod {p^{k-v+1}}
 \qquad(1\le v\le k).
\]
Here \(b\) is a unit modulo \(p^k\), so the translated variable remains uniform. If \(p\nmid v\) there are no solutions. If \(p\mid v\), the conditional probability is \(p^{-(k-v)}\), including probability one for \(v=k\). For \(v\ge k+1\) all inputs qualify. Thus the local total is
\[
 (1-1/p)p^{-k}
 +\sum_{\substack{1\le v\le k\\p\mid v}}(1-1/p)p^{-v}p^{-(k-v)}
 +p^{-(k+1)}
 =p^{-k}\left(1+(1-1/p)\lfloor k/p\rfloor\right).
\]
For fixed \(s\) the local conditions involve distinct Chinese-remainder coordinates of the uniform \(L(w)\); their conditional probabilities multiply and each depends only on its own valuation \(v\). Summing the geometric weights gives the stated product for \(\Delta(q)\). On \(s=1\) the condition is simply \(L(w)=0\), giving the unit-conditioned assertion. For \(q=1\) both densities equal one.

## Individual residue classes

Conditional on fixed \(s\), \(D(n)=w(D(s)+sL(w))\) is invariant in law under multiplication by every unit modulo \(q\), since \(w\) is uniform on units and independent of \(L(w)\). The same holds after summing over \(s\). The units act transitively on the residues \(a\) with a given \(g=\gcd(a,q)\). Each such residue therefore has density
\[
 \frac1{\varphi(q/g)}\sum_{d\mid q/g}\mu(d)\,\Delta(gd).
\]
This follows by Möbius inversion of the event \(\gcd(D(n),q)=g\). In particular, the full residue distribution is uniform exactly when every prime exponent in \(q\) is less than its prime. In that case \(\Delta(d)=1/d\) for every \(d\mid q\), which gives density \(1/q\) for each residue. If any exponent reaches its prime, the zero residue already exceeds \(1/q\).
