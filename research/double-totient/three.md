# The three-prime-factor cases of Firoozbakht’s double-totient equation

Write φ for Euler’s totient, σ for the sum of positive divisors, and Ω for the number of prime factors counted with multiplicity. Firoozbakht asked in 2005 whether 369 is the only composite solution of σ(n) = 2n − 3φ(φ(n)). Among composites with Ω(n) ≤ 3, the equation admits exactly the following descriptions. In both lines q must be prime.

| Form of n | Necessary and sufficient conditions |
|---|---|
| 4q | q = 6v+1, v > 1, gcd(v,6)=1, and 2φ(v) = v−1 |
| 9q | q = 8v+1, v odd, gcd(v,3)=1, and 6φ(v) = 5v−1 |

The first line requires a composite counterexample to Lehmer’s totient conjecture. The second includes v=5, giving n=369. The characterizations leave the existence of further solutions open. [Firoozbakht’s original problem](https://oeis.org/A110074) · [D. H. Lehmer, “On Euler’s totient function” (1932)](https://doi.org/10.1090/S0002-9904-1932-05518-3)

**Elementary exclusions.** Every solution is deficient, so a multiple of six cannot occur: the distinct divisors n, n/2, n/3 and n/6 already sum to 2n. For an even solution, 3 does not divide n, hence σ(n) is nonzero modulo 3. The exponent of 2 in n must be even, since σ(2^a) is divisible by 3 for odd a. Among even numbers in the stated range only 4 and 4q with q an odd prime survive, and 4 fails directly.

For an odd composite with at least two distinct prime factors, M=φ(n) is divisible by 4 and exceeds 4 (the smallest product of two distinct even prime predecessors is 8). Therefore 4 divides φ(M). Indeed, write M=2^a u with u odd. If a≥3 the power of two contributes 4, while a=2 forces u>1 and φ(u) even. The original equation gives σ(n) ≡ 2 mod 4. Exactly one odd prime has odd exponent in n. Both that exponent and its prime must be 1 modulo 4: for an odd prime r and odd exponent e, the geometric sum factors into (r+1)(1+r²+…+r^(e−1)), whose second factor has the parity of (e+1)/2. This excludes the squarefree cases with two or three prime factors. An odd prime square has odd σ and even right side. For an odd prime cube p³, p divides φ(φ(p³)) because p² divides φ(p³); yet σ(p³) is 1 modulo p. This excludes all the odd prime powers in the stated range.

**Two distinct odd primes.** The remaining odd case is n=p²q with distinct odd primes and q ≡ 1 mod 4. Put M=p(p−1)(q−1). Expanding the original equation gives
\[
M-3\varphi(M)=q+2p+1.
\]
If p≥5, q is not 3. Were q ≡ 2 mod 3, the factor q+1 of σ(n) would contradict σ(n) ≡ 2n mod 3. Thus q ≡ 1 mod 3 and q≥13. The distinct primes 2, 3 and p divide M, giving 3φ(M) ≤ M(1−1/p). Consequently q+2p+1 ≥ M/p=(p−1)(q−1), impossible since (p−2)(q−3)>6. Hence p=3.

Set u=q−1. For n=9q the equation reads 3φ(6u)=5u−8. It follows that q ≡ 2 mod 3. Since u is even and coprime to 3, φ(6u)=4φ(u). Write u=2^a v with v odd. We have a≥2 since q ≡ 1 mod 4. The equation 12φ(u)=5u−8 forces a=3. At a=2 its right side has exactly two factors of 2 while its left has at least three. For a≥4 the right side has exactly three factors of 2 and the left has at least five. Substituting u=8v gives exactly 6φ(v)=5v−1. The same substitutions in reverse give sufficiency.

**The even case and Lehmer’s equation.** For n=4q with odd prime q, direct evaluation gives 6φ(q−1)=q−7 because φ(4q)=2(q−1) and q−1 is even. Consequently q=6v+1 and φ(6v)=v−1. This forces v>1. If a prime r divides both 6 and v, then r² divides 6v, so r divides φ(6v)=v−1, a contradiction. Thus gcd(6,v)=1 and φ(6v)=2φ(v). These steps reverse for the stated candidates. A prime v cannot have 2φ(v)=v−1, so any such v is composite.
