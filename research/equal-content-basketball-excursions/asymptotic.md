# Kotěšovec’s asymptotic for A215570

The [ProveIt manuscript](https://github.com/VladimirReshetnikov/ProveIt/commit/c58206ca101d4744a015a0f0104646109357d943) previously derived Kotěšovec’s leading term and higher corrections. This note independently derives the leading constant from the coefficient formula.

Let a(n) be the cardinal of the original labeled-position words, as defined by Alois P. Heinz. Using the equal-content excursion formula, put
\[
 U(z,w)=\frac{(1+z)^3(1+w)(w+z)}{(1-z)^2}.
\]
Expanding the last two factors shows that the exact count is
\[
 a(n)=\frac{(5n)!}{(n!)^2(3n+1)!}[z^n w^n](1+z) U(z,w)^n.
\]
Set \(r=(3-\sqrt5)/2\), \(z_0=r^2\), \(w_0=r\). Give each monomial of \(U\) probability proportional to its coefficient times \(z_0^i w_0^j\), and write \(Y=(i,j)\) for its random exponent. The two mean coordinates are
\[
 3z_0/(1+z_0)+2z_0/(1-z_0)+r/(1+r)=1,
 \qquad r/(1+r)+1/(1+r)=1.
\]
The factorization realizes the monomial as a sum of three independent Bernoulli exponents and two geometric exponents on the first axis, one Bernoulli exponent on the second axis, and the exponent of the final factor \(w+z\), chosen between (0,1) and (1,0). All factors are independent. Writing \(c=r/(1+r)^2=1/5\) and \(A=3z_0/(1+z_0)^2+2z_0/(1-z_0)^2=11/15\), the covariance has entries \(A+c,-c,2c\) in positions (1,1), (1,2), (2,2), with determinant \(1/3\). The first- and second-axis Bernoulli increments generate both primitive axes as differences of support points. The tilted law is therefore aperiodic on the full integer lattice, and its geometric tails give finite moments.

The two-dimensional lattice local central limit theorem gives both probabilities at offsets (0,0) and (−1,0) from the n-step mean as asymptotic to \(1/(2\pi n\sqrt{1/3})\). Restoring the tilt for each term accounts for the separate factor \(1+z_0\) in the leading coefficient. Since \(r^2-3r+1=0\), one has \(U(z_0,w_0)/(z_0w_0)=27\). Stirling’s formula gives
\[
 \frac{(5n)!}{(n!)^2(3n+1)!}
 \sim \frac{\sqrt{5/3}}{6\pi n^2}\left(\frac{5^5}{27}\right)^n .
\]
Consequently
\[
 a(n)\sim \frac{3\sqrt5-5}{8\pi^2}\frac{5^{5n}}{n^3}.
\]
This is the constant stated by Václav Kotěšovec on September 6, 2016. [OEIS A215570](https://oeis.org/A215570) · [Kauers and Koutschan](https://cs.uwaterloo.ca/journals/JIS/VOL26/Koutschan/kout4.pdf)
