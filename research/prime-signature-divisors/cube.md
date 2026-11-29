# A largest-prime cube bound for Murthy’s equation

Let F(n) be the sum of the least divisors representing the distinct prime signatures among divisors of n, with the empty signature contributing 1. Murthy asked whether 18 is the only positive integer with F(n)=2n. Write S(X) for the number of solutions up to X, and P(n) for the largest prime factor of n>1. The earlier comparison gives S(X)≤2G₂(X), where Gⱼ(X) counts integers 2≤z≤X with P(z)ʲ dividing z. [Murthy’s problem](https://oeis.org/A086469) · [Earlier square comparison](https://github.com/Mapika/open-math-agents/blob/56f0e3cc4771581855d9d8db52341ba4448022cb/research/prime-signature-divisors/density.md)

**Theorem.** For every real X≥2,
\[
 S(X)\le (3+2\log_2 X)G_3(X).
\]
Consequently, for each fixed \(0<c<2\),
\[
 S(X)\ll_c X\exp\!\left(-c\sqrt{\log X\,\log\log X}\right).
\]
Here \(\log_2 X\) in the finite bound means the logarithm to base 2. In the asymptotic bound \(\log\) is the natural logarithm.

Two structural facts will be used. First, for any fixed positive cofactor m and fixed exponent e≥1, at most one prime q not dividing m satisfies F(mqᵉ)=2mqᵉ. This is Theorem 2 of the earlier paper. Indeed, after dividing by mqᵉ, the contribution of each signature is the minimum of monomials whose powers of q are nonpositive. All contributions are nonincreasing in q, and the empty signature contributes the strictly decreasing 1/(mqᵉ). [Fixed-cofactor theorem](https://github.com/Mapika/open-math-agents/blob/99073e4c3408333684f8a7063aebd541e6c1ab60/research/prime-signature-divisors/proof.md)

Second, let G(m) denote the sum of the minima for signatures of length equal to the number of distinct primes of m. If p is prime and exceeds every prime factor of m, then
\[
 F(mp)=F(m)+pG(m),\qquad G(mp)=pG(m).
\]
Any divisor containing p and missing a prime of m can replace p by that smaller prime. The new minima therefore come precisely from full-support signatures, and are p times their corresponding minima in m. In particular, when p<q are both larger than every prime dividing m,
\[
 F(mpq)=F(m)+pG(m)+pqG(m).
\]

We count the solutions by the multiplicities of their largest primes. The unit, every prime power and every product of two distinct primes are excluded from the following decompositions without losing solutions. In fact F(1)=1; for a prime power qᵉ all divisors have different signatures, giving F(qᵉ)≡1 mod q. For primes p<q, F(pq)=1+p+pq<2pq.

1. If q=P(n) occurs at least three times, count n itself in G₃(X).
2. If q occurs exactly twice, write n=mq². Then m>1 and P(m)<q. Send n to z=mP(m)²≤n. We recover m=z/P(z)², and the fixed-exponent theorem with e=2 determines at most one q. This class contributes at most G₃(X).
3. Suppose q occurs once, write n=mq, and let p=P(m). If p occurs at least twice in m, send n to z=mp≤n. Since P(z)=p and p³ divides z, this maps into the set counted by G₃(X). Recover m=z/P(z); there is at most one q by the fixed-exponent theorem with e=1.
4. Suppose q and the second-largest prime p both occur once. Write n=mpq with m>1 and P(m)<p<q. The formula for F(mpq) and the equation F(n)=2mpq give p∣F(m). Send n to z=mP(m)²≤mpq. As in case 2, z determines m and satisfies P(z)³∣z. For each possible p, the fixed cofactor mp determines at most one q. The number of possible p is at most the number of distinct prime divisors of F(m). Since 1≤F(m)≤m², this is at most \(\log_2 F(m)\le2\log_2 X\). The estimate F(m)≤m² follows by bounding each of at most m selected divisors by m.

The sum of these four bounds proves the finite comparison. De Koninck and Moineau state, for every fixed integer j≥2, that \(G_j(X)=X\exp(-(1+o(1))\sqrt{2(j-1)\log X\log\log X})\). Their convention P(1)=1 includes the unit in the count; adding one to our count leaves this asymptotic unchanged. They trace the method to Ivić and Pomerance. Set j=3. The logarithm of the prefactor \(3+2\log_2 X\) is \(o(\sqrt{\log X\log\log X})\), giving every fixed c<2. The bound concerns the size of the exceptional set; uniqueness of 18 remains open. [De Koninck and Moineau, §2.2, equation (3)](https://cs.uwaterloo.ca/journals/JIS/VOL21/DeKoninck/dek22.pdf) · [Ivić and Pomerance](https://math.dartmouth.edu/~carlp/paper48.pdf)
