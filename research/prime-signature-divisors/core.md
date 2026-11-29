# Finitely many solutions for each powerful part of Murthy’s equation

Let F(n) be Murthy’s sum of least divisor representatives for prime signatures, and let G(n) be its subsum over signatures whose length equals the number of distinct prime factors of n. Set F(1)=G(1)=1. For each integer n≥1, write n=HP, with H the product of the prime powers of n whose exponents are at least two and P the product of its primes of exponent one. The factors in P may occur anywhere in the ordering of the prime factors of n.

**Theorem.** Put B(H)=max(F(H),2G(H)). If F(n)=2n, then G(H)<2H, and every prime q dividing P satisfies
\[
 q\bigl(2H-G(H)\bigr)\le B(H).
\]
Consequently, fixing H leaves only finitely many possible solutions, each obtained by multiplying H by a squarefree product of primes at most ⌊B(H)/(2H−G(H))⌋ and coprime to H.

For any prime r not dividing m, the signatures occurring on divisors of mr consist of the old signatures of m and the full-support signatures of m with one exponent 1 appended. Indeed, a divisor containing r and omitting some prime s of m can replace r by s and so has a signature already present in m. Every other divisor containing r uses all primes of mr. Dividing it by r gives a full-support divisor of m, and deleting one exponent 1 uniquely recovers its signature there. Thus the minima of the old signatures can only decrease, while the new full-support minima are exactly r times their former full-support minima. This proves
\[
 F(mr)\le F(m)+rG(m),\qquad G(mr)=rG(m).
\]
For example F(6)=9 while F(3)+2G(3)=10, so the inequality can be strict for an interleaved prime.

For any squarefree P coprime to H, induction on its prime factors gives G(HP)=PG(H) and F(HP)≤PB(H). For the induction step, adjoining a new prime r multiplies G by r, and the normalized total F(HP)/P changes to a value at most B(H)/r+G(H)≤B(H).

In a solution n>1, the empty signature contributes 1 to F(n) and is absent from G(n). Hence PG(H)=G(n)<F(n)=2HP, so the positive integer 2H−G(H) is at least 1. For any q dividing P, write P=qR. Applying the one-prime inequality at HR gives
\[
 2HqR=F(HRq)\le F(HR)+qG(HR)\le R B(H)+qR G(H).
\]
Cancel R to obtain the bound. The argument also works for an arbitrary positive H and any squarefree P coprime to it. Applying it to the canonical powerful part yields the stated finiteness. The uniqueness of 18 remains open.

[Murthy’s sequence](https://oeis.org/A086469) · [Prior larger-prime identity](https://github.com/Mapika/open-math-agents/blob/56f0e3cc4771581855d9d8db52341ba4448022cb/research/prime-signature-divisors/density.md)
