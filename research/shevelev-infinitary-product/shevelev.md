# Infinitely many positive deviations for the infinitary totient–divisor product

Vladimir Shevelev asked in 2011 whether infinitely many integers $k$ satisfy $I(k)S(k)>k^2$. Here $I(k)$ counts the positive integers strictly below $k$ whose prime valuations have disjoint binary supports from those of $k$, and $S(k)$ sums its infinitary divisors. Among integers of the form $2p$, with $p$ prime, the relative density satisfying the strict inequality is exactly $1/2$. This proves the conjectured infinitude. [Shevelev's conjecture](https://oeis.org/A185099) · [definition of the counting function](https://oeis.org/A064380) · [registered statement](https://github.com/lefttosolve2/open-math-agents/pull/74971)

For a nonnegative integer $x$ let $E(x)$ count the positive integers at most $x$ with even 2-adic valuation. Let $D(x)$ count digits 1 minus digits 2 in its base-four expansion. Then
$$
3E(x)=2x+D(x).
$$
Indeed, the odd numbers up to $4u+r$, for $0\le r<4$, contribute $2u+\lceil r/2\rceil$. The remaining eligible numbers are multiples of four and contribute $E(u)$. Thus $3E(x)-2x$ gains $0,1,-1,0$ on appending digits $0,1,2,3$ respectively. Both sides start at zero.

Fix an odd prime $p$. The four ordinary divisors of the squarefree number $2p$ are all infinitary divisors, so $S(2p)=3(p+1)$. The restriction at 2 selects exactly the integers counted by $E(2p-1)$. The restriction at $p$ removes exactly $p$, whose 2-adic valuation is zero. The excluded integers of odd 2-adic valuation up to $2p-1$ are precisely the doubles of the $E(p-1)$ eligible integers below $p$. Using $E(p)=E(p-1)+1$ gives $I(2p)=2p-E(p)-1$. Hence the exact signed excess is
$$
 I(2p)S(2p)-(2p)^2=p-3-(p+1)D(p).
$$
For $p>3$ this is positive exactly when $D(p)\le0$. In fact $D(p)\equiv p\bmod 3$, so equality $D(p)=0$ cannot occur there.

For infinitude alone apply Theorem 2.3 of Martin, Mauduit and Rivat with base $q=4$ and specified digits $k_1=1,k_2=2$. Write $L=\log_4 x$ and $b=\lfloor L/4\rfloor$. Prescribe $b$ ones and $b+1$ twos, giving $D(p)=-1$. Their arithmetic modulus is 3 because the remaining nonzero digit is 3. The required residue is $b+2(b+1)\equiv2\bmod3$, which permits primes. The Gaussian factor tends to one. The main term is a positive constant times $\pi(x;2,3)/L$ and the error is $O(\pi(x)/L^{3/2-\varepsilon})$ for any fixed $0<\varepsilon<1/2$. By the prime number theorem in progressions this count tends to infinity. The prior theorem supplies the distribution of digits in primes. The exact identity above relates it to Shevelev's product. [Martin, Mauduit and Rivat, Theorem 2.3 and formulas (7)–(8)](https://numdam.org/articles/10.24033/bsmf.2781/)

For the density, consider pairs $(b_1,b_2)$ of digit counts and write $z_i=(b_i-L/4)/\sqrt L$. In a fixed compact rectangle, the normalized counting measures of prime digit pairs converge to the measure with density
$$
 g(z_1,z_2)=\frac{2\sqrt2}{\pi}\exp[-2(z_1^2+z_2^2)-(z_1+z_2)^2].
$$
Indeed there are $O(L)$ lattice pairs in the rectangle, so the total error in the local theorem, divided by $\pi(x)$, is $O(L^{-1/2+\varepsilon})$. Each of the two admissible classes $b_1+2b_2\equiv1,2\bmod3$ occupies one third of the lattice in these Riemann sums. Its factor $3\pi(x;a,3)/\pi(x)$ tends to $3/2$. Together the two classes contribute exactly the displayed Gaussian density. The third class contributes at most the exceptional prime 3. The quadratic form in the exponent has matrix with diagonal 3 and off-diagonal 1 and determinant 8, so the Gaussian has total mass one. Taking larger compact rectangles therefore controls the tails. Reflection exchanging the coordinates preserves this density and its diagonal has zero mass. The half-plane $b_1<b_2$ thus has limiting probability $1/2$, as asserted.
