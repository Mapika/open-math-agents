# A composite passing the Fibonacci polynomial congruence

Let F₀(X)=0, F₁(X)=1 and Fₘ₊₂(X)=XFₘ₊₁(X)+Fₘ(X). Pedja asked whether n ≥ 2 is prime if and only if the sum of Fₙ(k) for k=0,…,n−1 is −1 modulo n. The posted answer proves the forward implication. The composite

    n = 12,551,851,215,845,453 = 19,739 × 20,051 × 31,713,677

satisfies the congruence. This refutes the converse in the original question and the exact registered statement. [Original question and answer](https://math.stackexchange.com/questions/2730611/a-congruence-involving-fibonacci-polynomials) · [Registered statement](https://github.com/lefttosolve2/open-math-agents/pull/34307/files)

## The first moment

Write Sₘ(p)=∑ₓ Fₘ(x) in the field with p elements, summing over every x in that field once. The Fibonacci recursion gives

    ∑ₘ≥₁ Fₘ(x) T^(m−1) = 1/(1−xT−T²).

In the rational function field over this field, the logarithmic derivative of ∏ₓ(Z−x)=Zᵖ−Z gives ∑ₓ 1/(Z−x)=−1/(Zᵖ−Z). Substitute Z=(1−T²)/T and divide both sides by T. In characteristic p, (1−T²)ᵖ=1−T²ᵖ, so, for each odd prime p,

    ∑ₘ≥₁ Sₘ(p) T^(m−1) = −T^(p−1)/((1−T^(p−1))(1+T^(p+1))).

The denominator has constant term 1, so expansion at zero is valid. Consequently Sₙ(p) equals the negative, reduced modulo p, of the signed sum of (−1)ʲ over nonnegative solutions of

    (p−1)i + (p+1)j = n−p.

The first moments of Fibonacci polynomials over finite fields have also been studied by Fernando and Rashid. The calculation above includes multiplicities and supplies the particular congruence needed here. [Fernando and Rashid, section 5](https://arxiv.org/abs/1712.07723)

## The certificate

For each prime factor p of this odd n put h=(p−1)/2 and N=(n−p)/2. Since (p+1)/2=h+1, the allowed j are precisely j₀,j₀+h,… up to J, where j₀=N mod h and J=⌊N/(h+1)⌋. In the table, L=1+⌊(J−j₀)/h⌋ and C is the integer sum of their signs. If h is even, C=(−1)^j₀ L. If h is odd, C=(−1)^j₀ (L mod 2).

| p | (n/p) mod p | j₀ | J | L | C |
|---:|---:|---:|---:|---:|---:|
| 19,739 | 19,738 | 1,267 | 635,858,724,205 | 64,429,905 | −1 |
| 20,051 | 1 | 1,176 | 625,965,051,656 | 62,440,405 | 1 |
| 31,713,677 | 15,222,565 | 7,611,288 | 395,786,675 | 25 | 25 |

Trial division through the integer square root verifies that all three factors are prime. Every residue modulo p occurs exactly n/p times in the source interval 0,…,n−1. Since Fₙ has integer coefficients, the source sum is congruent to −(n/p)C modulo p. In each row (n/p)C is 1 modulo p. In the last row, 15,222,565 × 25 = 12 × 31,713,677 + 1. The factors are distinct, so the Chinese remainder theorem gives −1 modulo their product, as claimed.

The accompanying Python program reproduces the factorization, verifies primality by trial division, checks the three complete local sums, and independently tests the coefficient formula against literal polynomial recurrence evaluation on small fields.
