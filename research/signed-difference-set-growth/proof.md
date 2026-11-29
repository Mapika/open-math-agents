# The exponential growth rate of signed difference sets of permutations

Let A(n) count the distinct signed difference sets in [Baohua Tian's A343419](https://oeis.org/A343419). The [sharp order estimate](sharp_order.md) proves $A(n)=\Theta(2^{n/2})$. In particular its exponential growth constant is √2. Below is an initial argument for the growth constant using numerical semigroups and shattering. The [three-defect argument](thresholds.md) describes the extra constraint on signs used in the sharp estimate. A separate elementary bound, valid for every n≥2, is
$$
  2^{1+\lfloor(n-2)/2\rfloor}\le A(n)<4\,3^{(n-1)/2}.
$$
The entry gives a global bound of order 3ⁿ. Its conjecture compares consecutive terms, A(n)≤2A(n−1). The argument below also proves that comparison for the subclass in which all spacings that have a single sign have the same sign. The full adjacent-size comparison remains open here.

## Encoding

Write m=n−1 and let p_i be the position of the value i in a permutation of 0,…,m. For each d between 1 and m, inspect the signs of p_{i+d}−p_i for all 0≤i≤m−d. Write + if they are all positive, − if they are all negative, and * if both occur. This word determines the source's difference set and conversely. A + records the presence of −d only, a − records d only, and * records both. Every nonempty permutation contributes the difference 0. The final spacing m has just one comparison, so it has a single sign. Reversing the permutation negates all signs.

Let a be the least spacing with a single sign. Reversal gives a bijection between the two possible signs at a. Normalize to +.

1. If d has sign + and d+a≤m, then d+a has sign +. For every start i, the two steps d and a are strictly increasing in position.
2. If d has sign −, then m<a+d−g, where g=gcd(a,d). Otherwise consider the integer points 0,g,…,a+d−g. The map x↦x+a mod (a+d) permutes them in one cycle. On their ordinary integer representatives a step has displacement +a or −d. Both strictly increase the position, which a cycle cannot do. In particular d+a>m.

## Counting by the least spacing

All multiples of a have sign +. For each 1≤r<a, list the spacings r,r+a,… up to m. The first is *, since r<a. Once a + appears all subsequent entries are +. A − can appear only at the final entry. Thus a chain of length one is forced, and a chain of length L≥2 has at most L+1 choices: the location of its first +, or an all-* chain, or one that ends in − after only stars. Multiplying gives an upper bound even if choices on different chains are incompatible.

Let B(m,a) count the normalized profiles of this type. If m≥2a, start the product bound at m=2a. Each of the a−1 chains then has length two, so the product is 3^{a−1}. Extending the interval by one increases the product for the affected chain by a factor (L+2)/(L+1)≤4/3. Extending at a multiple of a leaves the product fixed. Hence
$$
 B(m,a)\le 3^{a-1}(4/3)^{m-2a}
  =\frac{3^{m/2}}{3}\left(\frac4{3\sqrt3}\right)^{m-2a}.
$$
This comparison uses the upper-bound product as a function of m and a. It makes no assumption that realizable profiles extend or restrict between the two sizes.

For a>m/2, precisely m−a chains have length two; all other chains are singletons. Thus B(m,a)≤3^{m−a}. Summing the first bound over a≤m/2 uses every other power of 4/(3√3), and gives at most (9/11)3^{m/2}. The second sum, over a>m/2, is at most (√3/2)3^{m/2}. Therefore
$$
 A(n)=2\sum_{a=1}^m B(m,a)
 \le (18/11+\sqrt3)3^{m/2}<4\,3^{m/2}.
$$

## Realizing the profiles with one orientation

Consider profiles using only + and *. Their positive spacings form a set D⊆[1,m] containing m and closed under sums that do not exceed m. Conversely take any such D, and order the indices by the distinct integer scores
$$
  f(i)=i+(m+1)\,\mathbf 1_{\{0\}\cup D}(i).
$$
If d∈D, a pair i,i+d cannot go from the upper group of scores to the lower group, by truncated closure. Within either group the scores increase. Thus d always has sign +. If d∉D, the comparison from 0 to d decreases, while that from m−d to m increases. Ranking the scores gives a permutation with exactly the required profile.

Deleting m from D and adjoining all integers ≥m identifies the positive profiles with the numerical semigroups of conductor at most m; equivalently these consist of a truncated sum-closed subset of [1,m−1] and all integers ≥m, together with 0. Numerical semigroups by Frobenius number are tabulated in [A124506](https://oeis.org/A124506). Removing the membership bit at m−1 from a truncated subset leaves a truncated sum-closed subset of [1,m−2], with at most two preimages. This proves the doubling inequality for this subclass at consecutive n≥3; reversal gives the same statement with signs reversed. The cases n=1,2 follow directly for their union. The lower bound for all profiles follows by choosing an arbitrary subset of the integers strictly between m/2 and m, adjoining m, and counting both orientations. No two selected spacings sum to ≤m.

## The exponential growth constant

Let S be the set of spacings with a single sign, and P and N its positive and negative parts. If two members of S have the same sign, their sum belongs to S whenever it is at most m, by transitivity. If they have opposite signs, their sum exceeds m by the cycle argument in the encoding section, applied to those two spacings. Hence S is closed under sums up to m and contains m. Its union with zero and all integers greater than m is a numerical semigroup of conductor at most m. This map is injective on supports. The one-orientation construction above also shows that every such semigroup occurs as a support.

The number of supports is $O(2^{m/2})$. Indeed, Backelin proved the number of numerical semigroups of Frobenius number f is $O(2^{f/2})$, with separate asymptotic constants for the two parities. Sum this estimate over $1\le f<m$ and include the semigroup of all nonnegative integers. [Backelin (1990)](https://doi.org/10.7146/math.scand.a-12304) and [Li (2023), Theorem 1.1](https://escholarship.org/uc/item/38w3q7f8).

For a fixed support there are subexponentially many ways to assign the signs. Indeed,
$$
  (P+P)\cap(N+N)=\varnothing.
$$
If $p_1+p_2=q_1+q_2$ with $p_i\in P$ and $q_i\in N$, choose the labeling so that $p_1\ge q_1$ (take the largest positive-class summand and smallest negative-class summand). Then the successive indices
$$
  0,\quad p_1,\quad p_1-q_1,\quad q_2,\quad 0
$$
all lie in $[0,m]$. Their displacements are $p_1,-q_1,p_2,-q_2$, so every step strictly increases the permutation position. This contradicts return to zero. The argument allows the same summand twice.

Consider the family of positive subsets P arising on a fixed support S. If $T\subseteq S$ is shattered by this family, all its unordered sums of two elements, allowing repetition, must be different. Otherwise two different unordered pairs with the same sum have disjoint sets of participating elements after cancellation. Shattering would allow the members of the first pair to be positive and those of the second pair negative, contradicting the sumset separation. Thus $|T|(|T|+1)/2\le 2m-1$, the number of integers from 2 to 2m. The shattering dimension is at most $2\sqrt m$. The Sauer–Shelah lemma now bounds the number of signings on S by
$$
 \sum_{j=0}^{\lfloor 2\sqrt m\rfloor}\binom{|S|}{j}
 \le (m+1)^{1+2\sqrt m}.
$$
See [Sauer, *On the density of families of sets* (1972)](https://doi.org/10.1016/0097-3165(72)90019-2). This step counts all admissible signings, including both global orientations.

Multiplying the bounds for supports and signings, and applying the constructive lower bound above, gives $\log_2 A(n)=n/2+O(\sqrt n\log n)$. In particular $\lim_{n\to\infty} A(n)^{1/n}=\sqrt{2}$.

**Obstacle to a deletion proof for all profiles.** Normalize the largest gap to +. At n=6 the three profiles `**-++`, `**-*+`, and `**--+` jointly have just two possible profiles after deleting either the smallest or largest value from a witnessing permutation: `**-+` and `**--`. This is an exact six-element check, and disproves injectivity for that deletion rule. It allows alternative rules incorporating reversal or interior deletions.

## Finite enumeration

[The verification script](verify.py) uses one Boolean comparison for each two values and forbids the two cyclic orientations of every triangle. A tournament without a cyclic triangle is transitive, so its comparisons describe a permutation. For each gap the two output bits are the disjunctions of its positive and negative comparisons. A solver enumerates one orientation of the longest gap and blocks a Boolean *output* after its first realization. Thus different permutations with the same signed difference set are counted once. Reversal restores the other orientation. At n=0 and 1 there is a single set in each case. The algorithm agrees with the values checked against the original table at n=9, 15 and 20–23, and gives the following continuation. A [second calculation](verify_order.cpp) enumerates possible supports and tests the ordering constraints directly. The two calculations agree at each size below.

| n | 24 | 25 | 26 | 27 | 28 | 29 | 30 | 31 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| A(n) | 34,824 | 44,916 | 70,876 | 94,308 | 145,936 | 191,320 | 301,758 | 391,834 |
