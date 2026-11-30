# A positive-density set of smooth neighbors in Granvik’s criterion

Let C(n) be the positive rational defined by Granvik’s recursion, the ratio A277439(n)/A277440(n). Consider the set of integers n>2 for which both n−1 and n+1 are composite, all their prime factors are strictly smaller than √(n+1), and C(n)≠n.

**Theorem.** This set has positive lower natural density. Consequently the lower natural density of all indices for which C(n)≠n is strictly larger than log 2. The smooth set in the first assertion is disjoint from the indices covered by the earlier large-neighbor-prime theorem. The full converse conjectured by Granvik remains open. [Granvik](https://oeis.org/A277439) · [Previously proved large-prime case](https://github.com/Mapika/open-math-agents/blob/b201c955af5a430be45f8f4d7c90bb75bd941f97/research/granvik-large-prime/large-prime.md)

**Valuation lemma.** Let p≥7 be prime and n=pk+3s, with s equal +1 or −1 and n≤(p−2)². If k is even and k≥4 then v_p(C(n)/n)>0.

Write k=2h. For any a≥1 define
$$
f(a)=\big(\lfloor b/2\rfloor+1\big)\tau(u)-\mathbf{1}_{2\mid b},
 \qquad a=2^b u,\quad u\ \mathrm{odd}.
$$
Here τ counts the positive divisors. We obtain the explicit valuation
$$
v_p(C(n)/n)=f(h)+\mathbf{1}_{2\mid h}f(h/2)-\mathbf{1}_{3\mid h}f(h/3),
$$
where terms with false indicators are omitted. The function f is nonnegative, f(1)=0 and f(h)>0 when h≥2. If 3 divides h, the odd-part divisor count strictly decreases on dividing by 3, while b stays fixed. Hence f(h)>f(h/3), proving strict positivity.

To derive the formula, an edge x→y is a representation x=dy+e with d≥2, e=±1, y≥2. These are exactly the nontrivial factors in Granvik’s defining pair of products. Each path of length L≥1 from n with endpoint m contributes (−1)^L v_p(m) when the recursion for v_p(C(n)/n) is fully expanded. If p divides m and D is the product of the path divisors, then n=Dm+E where |E|≤D−1 by the geometric bound on its signed prefixes. In particular D(p−1)≤n−1<(p−2)(p−1), so D≤p−3 and |E|≤p−4. As E≡3s modulo p, necessarily E=3s. It follows that D divides k and the endpoint is p(k/D). Every contributing endpoint is below p², so its valuation is 1.

The converse path enumeration can now be done with integer offsets alone. For a prescribed nonzero offset r and current cofactor a, the first sign e and divisor d must satisfy d≥2, d divides a, and d divides r−e. The remaining offset and cofactor are (r−e)/d and a/d. A zero remaining offset forces immediate termination, since a nonempty suffix has offset congruent to its leading sign modulo its leading divisor and hence cannot be zero. Conversely, an admissible finite list terminating with remainder zero reconstructs a genuine path upwards from p times the final cofactor. Each intermediate is ≥2, and every edge represents an allowed factor. This is a bijective enumeration, including multiplicities.

For |r|=1, a nonterminal first step must have d=2, initial sign −r, and remaining offset r. A terminal step has sign r and an arbitrary divisor d≥2 of the remaining cofactor. Thus the signed contribution for |r|=1 is
$$
-\sum_{j=0}^{b}(-1)^j(\tau(a/2^j)-1)=-f(a),
$$
by pairing adjacent terms. For |r|=2, the only possible first step has d=3, e=−sign(r), with remaining offset sign(r); its signed contribution is therefore f(a/3) if 3 divides a, and zero otherwise. Finally, for r=3s, the first step with e=s has d=2 and leaves offset s. A first step with e=−s has d=4 or 2 and leaves offset s or 2s respectively. Inserting the signs of these three branches gives the displayed formula.

**Density argument.** Let P(m) denote the largest prime divisor of m≥2, and set P(1)=1. Define S by P(m)≤m^(1/2) and R by P(m)>m^(3/5). Tao and Teräväinen prove that these largest-prime-factor sets are stable and uniformly distributed in short intervals in their required sense, including fixed residue classes. Their supercritical three-set theorem asserts that for three such sets of positive densities whose sum exceeds 1, the set of x with x+1, x+2, x+3 in the respective sets has positive lower natural density. Their proof for prime-factor bands uses Matomäki and Radziwiłł’s short-interval theorem. [Tao and Teräväinen, *Value patterns of multiplicative functions and related sequences*, §1 and proof of the largest-prime-factors application](https://arxiv.org/abs/1904.05096)

The Dickman densities of S,S,R are 1−log 2, 1−log 2, and log(5/3). Their sum is 2−log(12/5)>1. Hence the set of j with j−1,j in S and j+1 in R has positive lower natural density. Remove those j for which j+1 is prime, a set of density zero. For every remaining sufficiently large j take n=2j−1 and p=P(j+1). Both n−1=2(j−1) and n+1=2j are composite and all their prime factors are at most max(2,√j)<√(n+1). On the other hand n+3=2(j+1)=pk has even k≥4, and p>(j+1)^(3/5) ensures n≤(p−2)² for all sufficiently large j. The lemma with s=−1 gives C(n)≠n. The affine map j↦2j−1 divides lower natural density by two, preserving positivity.

The upper-neighbor criterion on its own certifies a disjoint set of lower density at least log 2: for m≤X count composite multiples of primes p>√X, using uniqueness of such a prime and the sum of reciprocals of primes. Each gives n=m−1 with p²>n+1. Lower densities of disjoint sets are superadditive, giving the strict inequality in the second assertion. This argument gives no numerical value for the positive improvement. [Upper-neighbor density count](https://github.com/Mapika/open-math-agents/blob/b201c955af5a430be45f8f4d7c90bb75bd941f97/research/granvik-large-prime/density.md)
