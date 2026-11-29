# Smallest divisors of each prime signature

For a positive integer \(n\), let \(F(n)\) be the sum of the least divisor of \(n\) of each available prime signature. The signature of \(d=\prod p_i^{e_i}\) is the multiset of its positive exponents, so the empty signature contributes 1. Amarnath Murthy conjectured that \(F(n)=2n\) only at 18. [OEIS A086469](https://oeis.org/A086469)

**Theorem 1.** Among integers with at most two distinct prime factors, \(18\) is the only solution of \(F(n)=2n\).

If \(p\) is the smallest prime factor of \(n\) and its exponent is at least the exponent of every other prime, then \(F(n)\equiv1\pmod p\). Indeed, any divisor \(d>1\) coprime to \(p\) has a prime power \(r^j\) exactly dividing it. Replacing that power by \(p^j\) gives a smaller divisor with the same signature. This observation excludes every prime power, and \(F(1)=1\). Two distinct odd primes cannot support a solution either, since the sum of all divisors divided by \(n\) is less than \((3/2)(5/4)<2\).

It remains to consider \(n=2^a q^b\) for some odd prime \(q\), where \(1\le a<b\). A divisor \(2^i q^j\) has one other representative of the same signature precisely when the swapped exponents are allowed and distinct (this includes zero exponents). The larger representative is the one with \(i<j\). Subtracting those larger representatives from the ordinary divisor sum gives
\[
 F(n)=(2^{a+1}-1)(1+q+\cdots+q^b)-C,
 \qquad C=\sum_{j=1}^a(2^j-1)q^j.
\]
Writing \(D=2^{a+1}-1\), the equation \(F(n)=2n\) therefore yields
\[
 (2^{a+1}-q)q^b=D+(q-1)C.
\]
In particular \(q^{a+1}\mid D+(q-1)C\). Subtract consecutive coefficients in this last expression to obtain
\[
 D+(q-1)C=D-\sum_{j=1}^{a}2^{j-1}q^j+(2^a-1)q^{a+1}.
\]
Multiplying by \(2q-1\) and summing the geometric progression gives
\[
 q^{a+1}\mid (2q-1)(2^{a+1}-1)+q.
\]
The quantity on the right is positive and less than \(2^{a+2}q\), hence \((q/2)^a<4\). Also \(q\mid 2^{a+1}-1\) by the earlier congruence. Thus \(a\le3\). If \(a=2\), the size bound requires \(q<4\), which is incompatible with \(q\mid7\). If \(a=3\), the bound gives \(q=3\), but \(3^4\) does not divide \(5\cdot15+3=78\). If \(a=1\), the congruence forces \(q=3\), and the original equation becomes \(3^b=9\). Finally, the contributing divisors of 18 are \(1,2,6,9,18\), whose sum is 36.

**Theorem 2.** For each fixed prime signature there are finitely many solutions of \(F(n)=2n\). In particular, for fixed \(M\) and \(e\ge1\), at most one prime \(q\nmid M\) can satisfy \(F(Mq^e)=2Mq^e\).

Fix the list of positive exponents \((e_1,\ldots,e_k)\) and write \(n=\prod_i p_i^{e_i}\) with distinct primes. For any attainable signature \(s\), divide its smallest representative by \(n\). The resulting value is the minimum of \(\prod_i p_i^{j_i-e_i}\) over exponent vectors with \(0\le j_i\le e_i\) and signature \(s\). Each such monomial is nonincreasing in every \(p_i\). The empty-signature contribution \(1/n\) decreases strictly under every strict increase of one or more coordinates with the others nondecreasing. Consequently the tuples of primes realizing a solution form an antichain for coordinatewise comparison. Dickson's lemma gives finiteness. For completeness, every infinite sequence of natural numbers has an infinite nondecreasing subsequence: either some value occurs infinitely often, or every tail is unbounded. Extract such a subsequence successively in the finitely many coordinates to obtain two comparable tuples. The assertion for \(Mq^e\) follows from strict decrease in the single variable \(q\).

**Largest exponent recurrence.** Let \(q\nmid M\) be prime and let \(d\) be the largest exponent in the factorization of \(M\), taking \(d=0\) for \(M=1\). For \(b\ge d\),
\[
 F(Mq^b)=F(Mq^d)+F(M)\sum_{j=d+1}^b q^j.
\]
A divisor using exponent \(j>d\) must place that exponent on \(q\), so each of its signature minima is \(q^j\) times the corresponding minimum for \(M\). Signatures for different \(j>d\) are disjoint and have not occurred at level \(d\). For a solution with \(b>d\), the recurrence implies \(q^{d+1}\mid F(Mq^d)\) and gives a direct check on any candidate exponent through
\[
 [2M(q-1)-qF(M)]q^b=(q-1)F(Mq^d)-q^{d+1}F(M).
\]

**Theorem 3.** For each fixed \(M\), there are only finitely many solutions \(Mq^b\), even when the prime \(q\nmid M\) and its positive exponent \(b\) both vary. Every such prime satisfies \(q\le F(M)\). For any fixed allowable prime, at most one exponent beyond the largest exponent of \(M\) can succeed.

Indeed, when \(q>M\), each available divisor of \(M\) is smaller than every divisor using \(q\). Thus signatures already present in \(M\) contribute exactly \(F(M)\), and all other representatives are multiples of \(q\). Equality to \(2Mq^b\) forces \(q\mid F(M)\). When \(q\le M\), use \(M\le F(M)\).

For the exponent assertion, each least representative contributing to \(F(Mq^d)\) is among \(q^j u\), with \(0\le j\le d\) and \(u\) a least representative for \(M\). Consequently \(F(Mq^d)\le F(M)(1+\cdots+q^d)\). Dividing the recurrence by \(Mq^b\) gives the constant \(q F(M)/(M(q-1))\) plus
\[
 \frac{(q-1)F(Mq^d)-q^{d+1}F(M)}{(q-1)Mq^b}.
\]
The numerator is at most \(-F(M)<0\). Hence the ratio strictly increases for \(b\ge d\). The finitely many remaining exponents below \(d\) finish the proof.

**Theorem 4.** Among integers divisible by at most one distinct prime square, 18 is the only solution. This class permits arbitrarily many prime factors and has natural density approximately 94.33%.

For squarefree \(M=r_1\cdots r_k\) with increasing primes, the smallest divisor with \(i\) factors is \(r_1\cdots r_i\). In particular \(F(1)=1\), and adjoining a new largest prime \(r\) gives \(F(Mr)=Mr+F(M)\). It follows that \(F(M)/M\le3/2\): for \(M=1\) or a prime this holds directly, and thereafter each new largest prime is at least 3. Moreover, if the largest prime is at least 5, the same recurrence gives \(F(M)/M\le1+(3/2)/5=13/10\).

The smallest-prime observation in Theorem 1 excludes every squarefree integer greater than 1. Otherwise write \(n=Mq^b\) with \(M\) squarefree, \(q\nmid M\), and \(b\ge2\). Group divisors by the exponent of \(q\): each global minimum is among the products of some \(q^j\) and a minimum from \(M\). Therefore
\[
 \frac{F(n)}{n}\le\frac{F(M)}M(1+q^{-1}+\cdots+q^{-b})
 < \frac{F(M)}M\frac{q}{q-1}.
\]
This is less than 2 for \(q\ge5\). For \(q=2\), the smallest prime has the greatest exponent, as excluded in Theorem 1. For \(q=3\), any prime factor of \(M\) at least 5 gives the upper bound \((13/10)(3/2)<2\). The remaining \(M=1,2\) are covered by Theorem 1.

Charles R. Greathouse IV recorded the exact density of integers divisible by precisely one distinct prime square in 2016. Adding the squarefree density gives the class covered by Theorem 4. [A154945, 2 August 2016](https://oeis.org/A154945) · [A190641](https://oeis.org/A190641)

To compute the density, imposing squarefreeness at all primes has density \(\prod_p(1-p^{-2})=6/\pi^2\). Allowing exactly one divisible prime square \(p^2\) contributes the additional density \((6/\pi^2)/(p^2-1)\). The events are disjoint. These product densities follow by the Chinese remainder theorem for each finite set of primes, and the upper density of integers divisible by \(p^2\) for any \(p>y\) is at most \(\sum_{k>y}k^{-2}\), which tends to zero. The total is
\[
 \frac{6}{\pi^2}\left(1+\sum_{p\text{ prime}}\frac1{p^2-1}\right).
\]
Summing through one million already gives 0.94331636 to within \(10^{-6}\). Every possible counterexample beyond 18 must have at least three distinct prime factors, at least two occurring with multiplicity two or more.

**Finite verification with an unbounded last prime power.** The supplied standard-library Python program tests all \(Mq^b\) with \(M\le10{,}000\), \(q\nmid M\) prime and arbitrary positive \(b\). For \(b\le d\), the minimum of each signature divided by \(Mq^b\) is nonincreasing in the formal variable \(q>0\), and \(1/(Mq^b)\) is strictly decreasing. Integer bisection through \(F(M)\) finds every equality. For \(b>d\), the layer with exponent \(b\) contributes \(q^bF(M)\) and other positive terms remain. Thus \(F(M)\ge2M\) excludes a solution there. Otherwise the strict upper bound \(F(Mq^b)<F(M)q^{b+1}/(q-1)\) gives \(q<2M/(2M-F(M))\). In this finite prime range the largest-exponent recurrence tests a single candidate power exactly. The two surviving descriptions, \((M,q,b)=(2,3,2),(9,2,1)\), both give 18.
