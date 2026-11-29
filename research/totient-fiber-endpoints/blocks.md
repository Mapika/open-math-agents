# Multiplicities in totient fibers with divisible endpoints

Let $S(k)=\{x\ge1:\varphi(x)=k\}$ for $k\ge1$. Suppose $S(k)$ has at least two elements and its least element $u$ divides its largest. Torlach Rush conjectured that $|S(k)|$ is two or odd, and that when $5\mid u$ the count, if different from two, is one modulo four. We establish the second assertion whenever $\gcd(k,15)=1$, give higher congruences for unrestricted positive $k$ satisfying an explicit coprimality condition, and determine both assertions when $k$ is a power of two. [Rush's conjectures](https://oeis.org/A297475) · [Registered statement](https://github.com/lefttosolve2/open-math-agents/pull/71023)

Take $1\le t\le5$, and the first $t$ Fermat primes $F_i=2^{2^i}+1$, $0\le i<t$. Suppose $k$ is coprime to their product. Then there is $j\in\{0,\ldots,t\}$ such that precisely $F_0,\ldots,F_{j-1}$ among them divide $u$, and
$$
 |S(k)|\equiv 2^j+1\pmod {2^t}.
$$
For $t=2$ and $5\mid u$ we necessarily have $j=2$. For $t=1$, $3\nmid k$ and $3\mid u$ imply odd multiplicity.

**Endpoint facts.** If $x\mid y$ and $\varphi(x)=\varphi(y)$ with $x<y$, each step of multiplying by a prime either multiplies the totient by that prime (when already present) or by one less than it. Equality permits only adjoining 2 once to an odd integer. Thus the largest preimage is $2u$, as Rush observed. Every other odd preimage $w>u$ would give $2w>2u$ in the same fiber. In particular $u$ is its only odd element. This also handles $k=1$.

**Partition into blocks.** No $F_i^2$ can divide any preimage, since this would imply $F_i\mid k$. Every preimage can therefore be written uniquely as
$$
 2^a b\prod_{i\in I}F_i,\qquad (b,2F_0\cdots F_{t-1})=1.
$$
Fix $b$ and let $s$ satisfy $k=2^s\varphi(b)$; if there is no such $s$, the block is empty. As $I$ varies, $e=\sum_{i\in I}2^i$ runs through $0,\ldots,2^t-1$ exactly once. To obtain $k$, require $s=e+\max(a-1,0)$. For each $e\le s$ there is exactly one even solution; if $e=s$ there is also exactly one odd solution. Consequently blocks with $s\ge2^t$ contain exactly $2^t$ preimages. A block with $s<2^t$ contains $s+2$ preimages and one of them is odd. There is exactly one such block, the one containing $u$.

If the odd element uses $F_i$ but misses $F_h$ with $h<i$, replace $F_i$ by $2^{1+2^i-2^h}F_h$. The totient is unchanged and the new value divided by $u$ is
$$
 2\frac{1+2^{-2^h}}{1+2^{-2^i}}>2.
$$
This contradicts maximality of $2u$. The subset at the odd element is therefore an initial segment, so $s=2^j-1$ there. Counting modulo $2^t$ proves the congruence.

**Exact classification for $k=2^s$.** List all Fermat primes in order of increasing index, allowing possible unknown further primes. Let their weights be the corresponding $2^i$. Then $2^s$ has divisible distinct endpoints if and only if $s$ is the sum of the weights in a finite initial segment of this list (including the empty segment). If the segment has $h$ primes then
$$
 |S(2^s)|=2^h+1.
$$
In particular both conjectures hold on this entire family, independently of how many Fermat primes exist.

Indeed every odd prime factor $p$ of a preimage must occur to exponent one, with $p-1$ a power of two. Primality of $1+2^d$ forces $d$ to be a power of two, by the factorization of $x^b+1$ for odd $b>1$. Moree and Roskam’s Lemma 3 gives the binary description of the odd candidate and a related inverse-totient minimum. Skuratovskii’s Theorems 2–3 use the subset-weight counting method for powers of two. At weight sum exactly $s$, the odd preimage and its double both occur; our count includes both. The endpoint criterion below uses those earlier descriptions. [Moree and Roskam](https://www.fq.math.ca/Scanned/33-4/moree.pdf) · [Skuratovskii](https://doi.org/10.26855/jamc.2019.03.001) · [A058214](https://oeis.org/A058214). For divisible endpoints the unique odd preimage has weight sum $s$. The same replacement argument excludes every gap among the Fermat primes below its largest factor. Conversely take the first $h$ primes. The next possible weight is larger than the sum of all selected weights, by uniqueness of binary expansion. Every subset of the selected factors thus gives one even preimage, and only the full subset gives an odd one, say $u$. Every proper subset with factors $I$ gives an even integer $x$ with
$$
 x/u=2\prod_{i\notin I}(1+2^{-2^i})^{-1}.
$$
This is at most two and is greater than one: the finite product over any nonempty set of weights is strictly below $\prod_{i\ge0}(1+2^{-2^i})=2$, by the telescoping identity $\prod_{i=0}^{m-1}(1+z^{2^i})=(1-z^{2^m})/(1-z)$. The full subset supplies $2u$, establishing that $u$ and $2u$ are indeed the endpoints. If $5\mid u$, at least two factors have been selected.

**A criterion for exactly two solutions.** Suppose the distinct endpoints are divisible as above and $2u<3k$. Then $S(k)=\{u,2u\}$. Indeed $\varphi(6b)\le b\varphi(6)=2b$, so a multiple of six in the fiber would be at least $3k$, above its maximum. If a preimage is $4b$ and $3\mid b$, it is already a multiple of six. If $3\nmid b$, the integer $6b$ has the same totient as $4b$, since both totients are $2\varphi(2b)$. Hence there are no multiples of four either. Every even preimage now has the form $2c$ for odd $c$, and $c$ is itself a preimage. Uniqueness of the odd preimage gives $c=u$. The endpoint lemma in the Lean proof uses mathlib’s divisibility criterion for equal totients, `Nat.eq_or_eq_of_totient_eq_totient`.
