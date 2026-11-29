# Every positive integer is an adjacent product in Shannon’s coprime walk

Scott R. Shannon’s A354803 starts at 1. After a term $u$, take the least positive $v$ coprime to $u$ for which the product $uv$ has not appeared on any earlier edge. For the companion sequence A354804, which records these products, **every positive integer occurs exactly once**. Consequently every prime power occurs as a term in the original walk. [A354803](https://oeis.org/A354803) · [A354804](https://oeis.org/A354804) · [Lean proof](Products.lean)

The source lists $1,1,2,3,1,4,\ldots$. Its registered conjecture asks whether every positive integer occurs as a term. Composite numbers with at least two distinct prime factors are the remaining case. For example, the product 6 can be realized by the terms 2 and 3 before either endpoint is 6. [Formal registration](https://github.com/lefttosolve2/open-math-agents/pull/83921)

Thomas Ordowski observed the connection between first appearances of primes and returns to 1 for the earlier unrestricted walk A088177. N. J. A. Sloane discussed the argument, and A088178 records the link between returns to 1 and product coverage. We use that idea with Shannon’s added rule that neighboring terms must be coprime. [A088177](https://oeis.org/A088177) · [A088178](https://oeis.org/A088178)

Rémy Sigrist also described first-prime behavior and the relation between returns to 1 and coverage of edge labels for the distinct least-common-multiple walk A317024. Its rule permits some noncoprime neighbors. [A317024](https://oeis.org/A317024)

**Returns to 1.** A prime larger than all terms and products so far is always admissible, so the walk continues indefinitely. Each edge product is new. Fix a prime $p$. Until $p$ divides some term, $p$ itself is admissible after every term: its product with the current term would be divisible by $p$, and no earlier edge product is. If $p$ never divided a term, every selected term would be at most $p$. That allows only finitely many products. Thus $p$ eventually divides a term, and the first such term is $p$ itself, by greedy minimality.

At that first appearance the incoming edge is the only edge so far whose product is divisible by $p$. If the preceding term is 1, there is a 1 beside $p$. Otherwise the incoming product is larger than $p$, so the product $p$ is unused and the next term is 1. Taking a prime larger than every term in any prescribed prefix, including one additional term, gives returns to 1 arbitrarily late.

**Exhaustion of the products.** Suppose a positive integer $m$ never occurred as a product. At every return to 1, $m$ would be admissible and the next choice would be at most $m$. Each such edge has a distinct product in $\{1,\ldots,m\}$. Infinitely many returns give a contradiction. This proves the product permutation.

Finally, if two coprime positive integers have product $p^k$, at least one endpoint is 1, since otherwise both would be divisible by $p$. The other endpoint is $p^k$. This proves the prime-power case of term coverage, including 1.

## The first multiple of a prime power

For each prime power $h=p^k$, the first term divisible by $h$ is exactly $h$. Before the first such term, neither endpoint of any completed edge is divisible by $h$. Since the endpoints are coprime, $h$ divides none of their products either. At the step that first chooses a multiple of $h$, the current term is coprime to that multiple and hence to $h$. The product of the current term with $h$ is new. The greedy choice is therefore at most $h$ and, being a positive multiple of $h$, equals $h$. The case $k=0$ is the seed 1. [Lean proof](FirstPower.lean)

## The missing value 2054

Shannon found that 2054 was the smallest term missing after a million steps. With the original one-based indexing, its first occurrence is at **1,029,381**. After ten million terms, the smallest missing value is **6790**. Two implementations independently reproduced both results. The [verification program](walk.cpp) tests every entry of the published OEIS b-file before recording these values. Compile it as C++17 and pass the downloaded [OEIS b-file](https://oeis.org/A354803/b354803.txt) as the sole argument. [Exact output](walk.out)

A finite waiting-time bound for the entire initial interval of edge labels is proved in [How long can an adjacent product be missing?](deadlines.md).
