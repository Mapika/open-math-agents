# How many primes must be omitted from a prefix?

Ron Gordon’s sequence starts with the list $1,2,3,5,7,\ldots$. Write $a(n)$ for the fewest entries that can be omitted from any initial segment so that its remaining entries sum to $n$. Gordon conjectured $a(n)\le3$ for every $n\ge2$ and reported verification up to $10^7$. An earlier public investigation identified the difficulty of making the summands distinct and keeping them inside the prefix. [OEIS A395056](https://oeis.org/A395056) · [earlier investigation](https://github.com/the-omega-institute/trureturing/issues/8095)

We prove the following partial results.

1. Gordon’s bound holds through $6\cdot10^{34}$ and for all sufficiently large $n$. The two ranges have not been shown to meet.
2. Exactly two omissions are needed for $X-(2+o(1))X/\log X$ positive integers $n\le X$. For every fixed $A>0$, the number needing three or more is $O_A(X/(\log X)^A)$.

Let $p_k$ be the $k$th prime and $S_k=1+\sum_{i=1}^k p_i$, with $S_0=1$. For $n\ge2$ choose the first $k$ with $n\le S_k$. The deficit $d=S_k-n$ satisfies $0\le d<p_k$. Thus every prime at most $d$ is available to omit. All positive integers have a representation with some number of omissions: the subset sums of the first terms cover the full interval from zero to their sum by induction, since each new prime is at most one plus the previous sum (use Bertrand’s postulate after checking $2,3,5$; for $k\ge3$, the sum of preceding terms including $p_k$ is at least $2p_k-1$ by induction using Bertrand). Alternatively the three bounds below can be read directly in terms of existence of omission sets.

## The explicit range

Put $B=4\cdot10^{18}$. Every even $e\in[8,B]$ is the sum of two **different** primes. Indeed Oliveira e Silva, Herzog and Pardi’s computation gives a minimal Goldbach partition whose smaller prime is at most $9781$ throughout this interval. For $e>19562$ it is strictly below $e/2$. For $8\le e\le19562$ the accompanying elementary sieve checks a prime strictly below $e/2$ for every even $e$. [Authors’ computation and minimal partitions](https://sweet.ua.pt/tos/goldbach.html) · [published paper](https://doi.org/10.1090/S0025-5718-2013-02787-1) · [small-case check](check.py)

For every even deficit $8\le d\le B$ omit these two primes. For an odd deficit $9\le d\le B+1$ omit 1 and the two distinct primes for $d-1$. For deficits $0,\ldots,7$ the lists are $\varnothing,\{1\},\{2\},\{3\},\{1,3\},\{5\},\{1,5\},\{7\}$. All are available whenever their sum is the first deficit.

This covers every $n\le 1+\sum_{p\le B}p$. In particular, Rosser and Schoenfeld’s inequalities $x/\log x<\pi(x)<1.25506x/\log x$ at $x=B,B/2$ give
$$
\pi(B)-\pi(B/2)>\frac{4\cdot10^{18}}{44}-\frac{1.26\cdot2\cdot10^{18}}{42}>3\cdot10^{16}.
$$
Here $\log B<44$ and $\log(B/2)>42$. Just the primes in this interval sum to more than $6\cdot10^{34}$. The large-range input is the published Goldbach computation. Our own sieve only has limit 19562. [Rosser–Schoenfeld, formulas (3.5)–(3.6)](https://doi.org/10.1215/ijm/1255631807)

## The eventual bound

We use the following consequence of Matomäki, Maynard and Shao. Every sufficiently large odd $M$ is the sum of three **pairwise distinct** primes in $[M/3-O(M^{3/4}),M/3+O(M^{3/4})]$. For distinctness, in the proof of their Theorem 2.1 using Proposition 3.1, the three reduced classes $b_i$ modulo $W=\prod_{p\le w}p$ may be chosen subject to their sum being $M$ modulo $W$. For large $M$, $11\mid W$. Modulo 11 take $b_1=1$ and choose $b_2$ outside $\{0,1,M-1,M-2,(M-1)/2\}$, then take $b_3=M-1-b_2$. The three classes are nonzero and distinct. For each other odd prime divisor of $W$, a sum of three nonzero residues giving $M$ exists: take $1,1,M-2$ unless $M=2$ in that field, in which case take $1,2,-1$. At modulus 2 take three ones. Apply the Chinese remainder theorem. The indicated proof returns a prime in each chosen class. [Matomäki–Maynard–Shao, §3](https://arxiv.org/pdf/1610.02017)

Fix $D$ above which this distinct triple exists with every summand at most $2M/5$. As $n$ tends to infinity, $p=p_k$ tends to infinity. Let $q,r$ be the next two primes.
- If $d$ is odd and $d\ge D$, use the triple for $M=d$ in the first prefix.
- If $d$ is even, append $q$. The new odd deficit is $M=q+d<2q$, so every summand is below $q$ for sufficiently large $n$.
- If $d$ is odd and $d<D$, append $q,r$. Now $M=d+q+r$ is odd and $M\le 2r+D$. For $r>2D$, $2M/5<r$, so all three primes are again available.

These choices cover all sufficiently large inputs. The paper gives no numerical threshold here that overlaps our explicit range.

## The distribution of the minimum

In a complete block $S_{k-1}<n\le S_k$, exactly one input needs zero omissions. Exactly $k$ need one omission, from $d=1,p_1,\ldots,p_{k-1}$. A later prefix, even after dropping its largest member, leaves at least $S_k$. An earlier prefix has total below $n$. Consequently up to $S_K$, counting the initial $n=1$, there are $K+1$ zeros and $K(K+1)/2$ ones. From $p_K\sim K\log K$ and $S_K\sim K^2\log K/2$, this gives $(2+o(1))X/\log X$ ones up to $X$. An incomplete last block contributes at most $K+1$ additional ones.

To bound inputs needing more than two, use the corollary of Coppola and Laporta’s Theorem 1 with width $(e/2)^{3/4}$. For every $A>0$, all but $O_A(Y/(\log Y)^A)$ even $e\le Y$ have a representation as two distinct primes each within $e^{3/4}$ of $e/2$. The corollary on each dyadic interval gives weighted count $\gg e^{3/4}$, since the singular series is bounded below. Terms involving a proper prime power contribute $O(\sqrt e\log^3 e)$, and the equal pair contributes at most $\log^2 e$. Summing the exceptional bound over dyadic intervals gives the stated cumulative estimate. [Coppola–Laporta, Theorem 1 and corollary](https://www.giovannicoppola.name/files/articoli/8_giovanni_coppola_number_theory_seminar_politecnico_torino_245.pdf)

In a block ending at $p$, cover even $d$ using the representation for $e=d$. For odd $d$ extend through $q$ and use $e=q+d$. Then both primes are available if $q-d\ge 2(2q)^{3/4}$, since $e/2+e^{3/4}\le q$. At most $O(q^{3/4})$ deficits are too close to the boundary. On each parity the map $d\mapsto e$ is injective, so the number of exceptions in the whole block is $O_A(p/(\log p)^A)$, using Bertrand’s $q<2p$.

Summing this bound through $S_K$ gives $O_A(S_K/(\log S_K)^A)$. For example, the blocks with $p<\sqrt{p_K}$ contribute at most $O(p_K)$ inputs in all, while $\log p\gg\log S_K$ on the remaining blocks by the prime number theorem. A partially completed last block costs at most $p_{K+1}=o(S_K/(\log S_K)^A)$. Subtracting these exceptions, the zeros and the ones gives the asserted count with minimum exactly two.
