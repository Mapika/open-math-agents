# A large prime factor detects a composite neighbor in Granvik's recurrence

Let C(1)=1, and let C(n) be the positive rational in the first column of Granvik's array (OEIS A277439/A277440). For n≥2 its defining products contain precisely C((n+δ)/d), where δ ranges over −1 and +1, d divides n+δ, and 2≤d≤n. Omitting factors C(1) has no effect.

**Theorem.** Suppose n>2, p is prime, p²≥n+1, and n−ε=pk is composite for some ε in {−1,1}. Thus k≥2. Write k=2^a u with u odd and let τ denote the divisor-counting function. Then
$$
 v_p(C(n)/n)=-\sum_{j=0}^a(-1)^j\bigl((a-j+1)\tau(u)-1\bigr)<0.
$$
In particular this settles the large-prime case of the square-root split proposed in LeftToSolve PR 131095. It does not settle Granvik's full conjecture.

**Proof.** Expand the p-adic valuation recursively down the divisor tree. An edge x→y means x=d y+e with d≥2 and e=±1. Keep y≥2 since v_p(1)=0 and C(1)=1. Such edges agree exactly with the original recurrence: for x≥2, the new y is smaller than x and d≤(x+1)/2≤x. Edges carry multiplicity. Each path of positive length L ending at m contributes (−1)^L v_p(m) to v_p(C(n)/n). This follows by induction on n; intermediate nodes also occur as endpoints. We need only paths ending at m divisible by p.

For its divisors d_1,...,d_L put D=∏d_i. Then n=Dm+E, where E=e_1+d_1 e_2+⋯+(d_1⋯d_{L−1}) e_L. Since each d_i≥2, the absolute offset is at most D−1 (bound the successive prefixes by D/2,D/4,...). Hence n≥D(p−1)+1. As n≤p²−1, D≤p. Also m≤(n+1)/2<p², so v_p(m)=1. For odd p, E≡ε mod p with |E|≤p−1 leaves only E=ε or |E|=p−1. In the latter alternative, unless E already equals ε, D=p. As D is prime the path then has one edge and |E|=1, contradicting p−1≥2. Thus E=ε. For p=2 the hypotheses force n=3, k=2, ε=−1 and C(3)=3/2, which gives the displayed formula separately.

Every suffix offset has odd or even integer value but is always nonzero: its leading sign is ±1 modulo its first divisor (or it is just the last sign). If a suffix has absolute offset 1 and still contains at least two signs, its leading sign must be the opposite of the suffix offset, its first divisor must be 2, and the remaining offset must equal the original suffix offset. Indeed, subtract the leading sign and divide by the first divisor; the result is a nonzero integer and the numerator has magnitude at most 2. Iterating forces d_1=⋯=d_{L−1}=2, the first L−1 signs all equal −ε, and the last sign equal ε.

Consequently D=2^{L−1}d_L divides k, and m=p k/D. Conversely each choice 2^j|k and d≥2 dividing k/2^j gives exactly one path, by taking j initial divisors 2 with signs −ε and a terminal divisor d with sign ε. Reconstructing from m upwards gives positive intermediate indices ≥2 because d_i y−1≥3 for y≥2; the endpoint and signs give exactly n. Thus there are τ(k/2^j)−1 contributing paths of length j+1. Summing proves the equality. Consecutive summands before alternation decrease by τ(u)≥1. Pairing them from the start leaves positive differences, and the final unpaired term, if present, is nonnegative. When a=0 the sole term τ(k)−1 is positive because k≥2. This proves strict negativity in all cases.

Source: Mats Granvik, https://oeis.org/A277439 and https://oeis.org/A277440 (2016). The split and the elementary forward implication are credited to https://github.com/lefttosolve2/open-math-agents/pull/131095 .
