# Odd prime obstructions in Adamchuk’s tangent numerator ratio

Let $R(n)$ be the numerator of $[x^{2n-1}]\tan x$ divided by the numerator of $[x^{2n}]\log\sec x$, both fractions in lowest terms, for $n\ge1$. Adamchuk conjectured in 2007 that $R(n)$ is a power of two. We prove that every odd prime divisor of any $R(n)$ violates Morishima’s Bernoulli-number conjecture. We also give the exact power of two for every $n$, settle every prime-power index, and check an unbounded family of indices using a published irregular-prime archive. [Adamchuk’s entry](https://oeis.org/A130654) · [registered statement](https://github.com/lefttosolve2/open-math-agents/pull/58989)

Write $s_2(n)$ for the sum of the binary digits and $v_p$ for the usual valuation. Then
$$
 v_2(R(n))=\min(s_2(n)-1,1+v_2(n)).
$$
This two-adic calculation also underlies the previously solved least-index problem A131262. The register for A130654 already records exclusion of 3 and the characterization of ratio one. [A131262 prior proof](https://github.com/lefttosolve2/open-math-agents/pull/51188)

**The obstruction.** If an odd prime $p$ divides $R(n)$, then $p\ge5$ and $p\mid n$. Write $n=p^r u$ with $p\nmid u$, and let $l$ be the least residue of $2n$ modulo $p-1$. Then $2<l\le p-3$, $p\mid\operatorname{num}(B_l/l)$, and
$$
 v_p\!\left(\frac{B_{2n}}{2n}\right)\ge(2p^{r-1}-1)u-2r+2,\qquad
 p^3\mid \operatorname{num}(B_{pl}).
$$
Morishima conjectured that the latter divisibility never occurs for these irregular pairs. Yamaguchi checked Morishima’s conjecture for $p<5500$, and Johnson’s higher-order irregular pairs give the same conclusion for $p<8000$. Kellner identifies it with his diagonal irregular pair $(p,l,l)$ of order two, and distinguishes it from the different Iwasawa condition involving $(p,l,l-1)$. [Kellner, Theorem 5.1 and remarks following Corollary 5.2](https://arxiv.org/pdf/math/0411498)

Indeed, if $T=[x^{2n-1}]\tan x=N/D$ is reduced, the second coefficient is $T/(2n)$ and hence $R(n)=\gcd(N,2n)$. The classical tangent formula is
$$
 T=(-1)^{n-1}\frac{4^n(4^n-1)B_{2n}}{(2n)!}.
$$
Von Staudt–Clausen gives $v_2(B_{2n})=-1$, and Legendre’s formula gives $v_2((2n)!)=2n-s_2(n)$. This proves the displayed two-adic identity. For $p=3$, von Staudt–Clausen gives valuation $-1$ for $B_{2n}$, and lifting the exponent gives $v_3(4^n-1)=1+v_3(n)$. The factorial absorbs $v_3(n)$.

For $p\ge5$ dividing $n$, Fermat and lifting the exponent give $v_p(4^n-1)\le r+u-1$. In detail, $p\mid 4^n-1$ iff $p\mid 4^u-1$, in which case the valuation increases by $r$, and $4^u-1<p^u$. The factorial contains at least $2p^{r-1}u$ factors of $p$, counted with multiplicity. If $p\mid R(n)$ then $v_p(T)\ge1$ and the stated lower bound on $v_p(B_{2n}/(2n))$ follows. It is at least one, and at least two except possibly $r=u=1$. In that exceptional case $2n=2p\equiv2\pmod{p-1}$ and $B_2/2=1/12$ is a $p$-adic unit, so Kummer’s congruence excludes it. The residue $l=0$ is excluded by von Staudt–Clausen and $l=2$ by the same unit argument. Kummer’s congruences first give $p\mid B_l/l$ and then, since $2n\equiv pl\pmod{p(p-1)}$, give $p^2\mid B_{pl}/(pl)$. The Euler factors in Kummer’s congruence are units; at these indices they are also one modulo $p^2$. This gives the claimed diagonal pair. [Kellner, higher-order Kummer congruences](https://doi.org/10.1090/S0025-5718-06-01887-4)

In particular the original conjecture holds at every index supported on primes satisfying Morishima’s condition, including every index supported on regular primes. At $n=p^r$ with $p$ odd, $2n\equiv2\pmod{p-1}$, unless $p=3$, already excluded. The two-adic formula gives $R(p^r)=2$ for every odd prime and $r\ge1$, since an odd integer greater than one cannot have just one binary one. For $n=2^r$ the ratio is one.

**Finite prime range, arbitrary index.** Buhler’s file is advertised as covering all primes through $39\cdot2^{22}=163577856$ and furnishing two half-power sums $s,t$ for each irregular pair. Its exact released bytes have two gaps in prime coverage, which we explicitly exclude below. The archive reports $S(l-1)/p$ and $S(l+p-2)/p$ modulo $p$, where $S(i)=\sum_{a=1}^{(p-1)/2}a^i$. We apply a separate linear test to this data for the diagonal condition. [Buhler’s dataset and file checksum](https://people.reed.edu/~jpb/bernoulli/)

For $h=pl$, set $Q_a=(a^{p-1}-1)/p$ and expand $(1+pQ_a)^l$ modulo $p^2$. This yields
$$
 S(h-1)/p\equiv (1-l)s+lt\pmod p .
$$
If $p^2\mid B_h/h$, this residue is zero. To see this, apply the Bernoulli-polynomial power-sum formula at $(p+1)/2$, Taylor expanding at $1/2$. The constant term is $(2^{1-h}-2)B_h/h$. The linear term vanishes because $B_{h-1}(1/2)=0$. The order-two Taylor term is divisible by $p^2$ since $h-2\not\equiv0\pmod{p-1}$, so $B_{h-2}(1/2)$ is $p$-integral. A term of order $j\ge3$ contains the factor $p^j\binom{h-1}{j-1}/j$ times a $p$-integral power of two and $B_{h-j}(1/2)$, which has valuation at least $-1$ by von Staudt–Clausen and $B_m(1/2)=(2^{1-m}-1)B_m$. Thus these remaining terms have valuation at least $j-v_p(j)-1\ge2$.

For each surviving pair the direct test computes $\sum_{a=1}^{p-1}a^h\pmod{p^4}$. This is congruent to $p B_h$: Faulhaber’s expansion at $p$ has zero quadratic term, and its cubic term $p^3 h(h-1)B_{h-2}/6$ is a multiple of $p^4$. Terms of degree four vanish since $B_{h-3}=0$; each term of degree $j\ge5$ has valuation at least $j-v_p(j)-1\ge4$ for $p\ge7$. All irregular primes here exceed five. Consequently each nonzero direct residue excludes the Morishima obstruction, including when $2^l\equiv1\pmod p$.

The uncompressed file matches Buhler’s published MD5 `a9b0eb7c97a5e9d2163936ea145d70a6`. An independent sieve of primes finds 9,163,831 primes in the full range. The archive has that many rows but only 9,099,631 distinct primes. The 64,200 absent primes occupy two intervals, $[63917461,64984559]$ and $[153567569,153660851]$. The remaining 4,578,239 irregular records, including duplicate rows, give only three zero residues in the half-sum test. The complete power-sum residues divided by $p^3$ modulo $p$ are respectively 32935 for $(130811,52324)$, 445702 for $(599479,359568)$ and 1695425 for $(2010401,1234960)$. All are nonzero. Our test is for Morishima’s diagonal condition. The published Iwasawa inequalities are separate, and the three exceptional pairs were already identified there by a different criterion. In particular Adamchuk’s conjecture follows for **every index whose prime factors are below 63,917,461**, and also for any index built from the other covered primes and any regular primes. No bound on the size of the index is needed. [Buhler and Harvey’s computation](https://arxiv.org/abs/0912.2121) · [Hart, Harvey and Ong, Section 7](https://arxiv.org/abs/1605.02398)

**All indices through 4,881,054,831.** We cross-checked the complete list of first-order irregular indices at every represented odd prime against Hart, Harvey and Ong’s independent table, obtaining byte-identical normalized lists. For each still-uncovered prime $p\le350000000$, let $l$ range over its irregular indices. Since $p\mid n$ and $2n\equiv l\pmod{p-1}$, writing $n=pv$ gives $2v\equiv l\pmod{p-1}$, hence $n\ge pl/2$. Over all 9,703,895 additional primes in the table up to 350 million, the minimum $pl/2$ is 4,881,054,832, at $(p,l)=(305065927,32)$. For any larger prime dividing a smaller index we have $1\le v\le13$ and the possible irregular index equals $2v$. The absolute numerators of $B_{2v}/(2v)$ for these thirteen values are all below 350 million, by the defining recurrence for the Bernoulli numbers. This proves the indicated prefix. The endpoint of the first-order computation is a candidate for further checking; it supplies no counterexample. [Hart, Harvey and Ong’s downloadable tables](https://web.maths.unsw.edu.au/~davidharvey/index.php?page=research)
