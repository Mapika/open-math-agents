# Finiteness and an exponent range for the Carmichael sequence A334133

For an integer \(K>2\), let \(m=\lambda(K)\) be the exponent of the group of units modulo \(K\), and let \(a\) be the least positive unit of order \(m\). Write \(P(x)\) for the largest prime divisor of \(x>1\). Thomas Ordowski’s sequence consists of the moduli satisfying
\[
 P(a^m-1)=P(m+1).
\]
The source suggests that its 34 displayed terms are all its terms. Amiram Eldar’s separate conjecture concerning the order of 2 at odd moduli is the subject of registration #72803. [Ordowski and Eldar’s OEIS entry](https://oeis.org/A334133) · [Definition of the least maximal-order unit](https://oeis.org/A111076) · [Registered statement](https://github.com/lefttosolve2/open-math-agents/pull/72803).

**Theorem.** The original sequence is finite. Its 34 listed terms comprise exactly the solutions with \(\lambda(K)<345600\). Every further term would satisfy
\[
345600\le m<\exp(10^6),\qquad 24\mid m,
\]
with both \(m+1\) and \(m/2+1\) prime. At the first surviving exponent, 345600, the necessary prime matching used below exists. Whether any further term exists remains open here.

## Finiteness uniformly in the base

Since \(-1\) has order two for \(K>2\), \(m\) is even and \(a\ge2\). Bilu, Gun and Hong proved that for every rational \(\gamma\ne0,\pm1\) and every integer \(m\ge\exp(10^6)\), there exists a prime \(r\) with positive valuation in \(\gamma^m-1\) and
\[
 r\ge m\exp\!\left(0.0005\frac{\log m}{\log\log m}\right).
\]
For these \(m\) the exponential factor exceeds 2, since \(x/\log x\) is increasing for \(x\ge10^6\). Apply the theorem with \(\gamma=a\). Then \(r>m+1\ge P(m+1)\), which rules out the defining equality. The uniformity in \(a\) permits the base to vary with \(K\). [Bilu–Gun–Hong, Theorem 1.2](https://arxiv.org/pdf/2108.09857) · [Journal publication](https://www.impan.pl/en/publishing-house/journals-and-series/acta-arithmetica/all/206/3/114963/uniform-explicit-stewart-s-theorem-on-prime-factors-of-linear-recurrences).

For each fixed even \(m\) there are only finitely many possible \(K\). Each odd prime power \(r^e\parallel K\) must have \((r-1)r^{e-1}\mid m\) and thus \(r\le m+1\). The two-part of \(K\) is at most \(2^{v_2(m)+2}\). These facts follow from the Carmichael exponent of a prime power and the Chinese remainder theorem. The uniform prime-factor theorem therefore implies finiteness for the full sequence.

## Distinct primitive primes

For \(a=2\), Schinzel’s estimate \(P(2^m-1)\ge2m+1\) for \(m\ge13\) rules out every such exponent directly. [Schinzel (1962)](https://doi.org/10.1017/S0305004100040561) · [Ford–Luca–Shparlinski (2009), p. 455](https://doi.org/10.1017/S0004972709000033).

Suppose henceforth that \(a\ge3\). For every divisor \(d>2\) of \(m\), the Bang–Zsigmondy theorem gives a prime \(r_d\) at which \(a\) has order exactly \(d\). Consequently \(r_d\equiv1\pmod d\), \(r_d\mid a^m-1\), and the primes for distinct orders are distinct. The exceptional pair for exponents above two is \((a,d)=(2,6)\), already dealt with. Under the defining equality every \(r_d\le m+1\). Thus in the bipartite graph with left vertices the divisors \(d>2\) of \(m\), right vertices the primes \(r\le m+1\), and edges given by \(d\mid r-1\), the left vertices must admit distinct representatives. [Roitman, Theorem 3](https://doi.org/10.1090/S0002-9939-97-03981-6).

Some consequences hold at arbitrarily large exponents. For \(m>12\), if \(m=2u\) with \(u\) odd, the primes for orders \(u,2u\) are each 1 modulo \(2u\) because they are odd. There is only one candidate up to \(2u+1\). If \(m=4u\) with \(u\) odd, the three orders \(u,2u,4u\) have only the two candidates \(2u+1,4u+1\). It follows that \(8\mid m\). The only available prime for order \(m\) is now \(p=m+1\). The distinct prime for order \(m/2\) must be \(q=m/2+1\). These two numbers exceed 3. If \(3\nmid m\), one of them is a multiple of 3. Hence \(24\mid m\).

In particular, any further term requires a primitive root \(a\) modulo \(p\equiv1\pmod{24}\). Quadratic reciprocity makes both 2 and 3 quadratic residues at such \(p\). This rules out bases with squarefree part 1, 2, 3 or 6. In particular, the complete set of original moduli with least maximal-order unit 3 is \(10,16,20,40,80\), by the small-exponent table and its direct computation below.

Feit’s stronger primitive-divisor theorem yields another necessary condition. The primitive primes for the two orders \(m,m/2\) are uniquely determined as \(p,q\). Both are the smallest primes their respective orders allow. For \(a\ge3,m>12\), Feit’s exceptional pairs for these orders do not apply. Consequently
\[
p^2\mid a^m-1,\qquad q^2\mid a^{m/2}-1 .
\]
This uses Feit’s definition of a large Zsigmondy prime, which includes the possibility of a repeated prime. Thus his theorem leaves these simultaneous divisibilities as a possibility. [Feit, §5, Theorem 5C](https://publi.math.unideb.hu/paper/3792/download/10_5486_PMD_1987_34_3-4_12.pdf) · [Roitman, Corollary 4 and Theorem 6](https://doi.org/10.1090/S0002-9939-97-03981-6).

## Finite certificate and exact small fibers

For each of the 172793 even integers \(14\le m<345600\), the accompanying verifier produces a set of at most six left vertices with fewer adjacent right vertices. It re-enumerates every prime neighbor of that set and compares the two cardinalities. This contradicts the distinct representatives required above. At \(m=345600\), it separately checks a matching covering all 118 divisors greater than two. This verifies where the matching test first permits an exponent; the existence of such a matching does not supply an integer term of the sequence.

For each even \(m\le12\), enumerate the products of the prime powers permitted by the inverse-fiber constraints, retaining those with exponent exactly \(m\). For each product \(K>2\), test successive coprime bases \(a\ge2\). The order is \(m\) exactly when \(a^{m/s}\not\equiv1\pmod K\) for every prime divisor \(s\) of \(m\). Factor \(a^m-1\) and \(m+1\) for the first such base and compare their largest prime factors. This gives the following complete fibers.

| \(m=\lambda(K)\) | All admissible \(K\) |
|---:|---|
| 2 | 3, 6, 12, 24 |
| 4 | 5, 10, 15, 16, 20, 30, 40, 60, 80, 120, 240 |
| 6 | 9, 21, 63 |
| 8 | none |
| 10 | none |
| 12 | 13, 35, 39, 45, 65, 91, 105, 117, 195, 273, 315, 455, 585, 819, 1365, 4095 |

These are precisely the 34 published terms. The complete calculation uses integer arithmetic and is reproducible with `python3 check.py`.
