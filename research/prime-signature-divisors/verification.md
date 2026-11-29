# All powerful parts through one hundred million

The powerful part of an integer is the product of its maximal prime powers with exponent at least two. **Among all integers with powerful part at most 100,000,000, the only solution of Murthy’s prime-signature equation is 18.** The integer itself, the number of its singleton prime factors, and their sizes have no prescribed cutoff. This is a computational corollary of the [fixed powerful-part theorem](core.md).

The [standalone checker](powerful.py) generates every powerful part $H$ in increasing order of prime factors, selecting each prime’s exponent from two upwards while the product stays within the input bound. It includes $H=1$. The earlier [classification](proof.md) already covers zero or one repeated prime. If 2 occurs in $H$ with maximum exponent, the least-prime congruence rules out every completion. Every other core is tested as follows.

1. Enumerate the divisors of $H$ and compute directly the sums $F(H)$ and $G(H)$ by sorting the positive exponent multiset and keeping its least representative. If $G(H)\ge 2H$, the fixed powerful-part theorem excludes every completion. Otherwise every singleton prime is at most $B=\lfloor\max(F(H),2G(H))/(2H-G(H))\rfloor$.
2. Enumerate all subsets of primes at most $\min(B,P(H))$ coprime to $H$, where $P(H)$ is its largest prime. For each subset compute the resulting initial integer $m$ and the exact sums $F(m),G(m)$ by divisor enumeration.
3. Test $F(m)=2m$. For each possible extension by larger primes, its first new prime $q$ must divide $F(m)$. Indeed, writing the subsequent prime products as $Q_j$, the [ordered adjoining identity](density.md) gives $F(mQ_k)=F(m)+G(m)\sum_{j=1}^kQ_j$. In any solution both $2mQ_k$ and every $Q_j$ are multiples of $q$. The checker therefore branches on precisely the available primes dividing $F(m)$, updates the sums to $F(m)+qG(m),qG(m)$, and repeats. Every branch uses increasing primes at most $B$.

Running `python3 powerful.py 100000000` with exact Python integers gives the following counts.

| Quantity | Count |
|---|---:|
| Powerful parts, including 1 | 21,044 |
| Covered by the zero- or one-repeated-prime theorem | 1,405 |
| Excluded by the least-prime obstruction | 10,307 |
| Excluded by the full-support sum | 879 |
| Remaining powerful parts | 8,453 |
| Initial singleton subsets examined | 30,050 |
| Total states tested, including initial subsets | 30,710 |
| Largest singleton-prime cutoff among remaining cores | 3,055 |
| Further solutions | 0 |

The known solution is $18=2\cdot3^2$, with powerful part 9. Eldar’s original table checked input integers through 10,000. The present cutoff concerns only their powerful parts. [Original sequence and table](https://oeis.org/A086469)
