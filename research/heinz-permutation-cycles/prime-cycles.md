# A liminf for powers of permutations that fix a prescribed half-set

Let $a(n)$ count permutations of $2n$ labeled points whose $n$th power fixes the first $n$ points individually. Alois P. Heinz introduced this sequence and its two-parameter array in 2014. Václav Kotěšovec conjectured in August 2014 that the lower limit of $a(n)/b(n)$ starts with the digits $1.128$, where $b(n)=(n-1)!^2 4^{n-1}/\sqrt n$. Its exact value is $2/\sqrt\pi=1.128379167\ldots$. [A246073](https://oeis.org/A246073) · [A246072](https://oeis.org/A246072)

For $n\ge2$, every permutation consisting of two disjoint $n$-cycles qualifies. Their number is
$$D_n=\frac12\binom{2n}{n}(n-1)!^2.$$
Indeed one chooses the first support and orders each support cyclically, and each permutation is counted twice. Thus $a(n)\ge D_n$. The central binomial coefficient asymptotic gives
$$\frac{D_n}{b(n)}=2\sqrt n\,4^{-n}\binom{2n}{n}\longrightarrow\frac2{\sqrt\pi}.$$

Now take a prime $p$. Call the prescribed $p$ points marked. Every cycle meeting a marked point has length dividing $p$, hence has length $1$ or $p$. Beyond the $D_p$ permutations, there are at most $p!$ with all marked points fixed. Each remaining permutation has a unique $p$-cycle, which contains at least one marked point. If $j$ unmarked points lie in this cycle, its support can be chosen in $\binom pj^2$ ways, and there are $(p-1)!$ cyclic orders. All $j$ marked points outside it are fixed. The $p-j$ remaining unmarked points can be permuted in at most $(p-j)!$ ways. Consequently
$$0\le a(p)-D_p\le p!+(p-1)!\,p!\sum_{j=0}^{p-1}\binom pj/j!\le p!+(p-1)!\,p!\,2^p.$$
After division by $b(p)$ the error is $O(p^{3/2}2^{-p})$. The lower comparison holds at every index and is sharp on the unbounded sequence of primes. This proves the claimed liminf.

The prime argument also gives an exact finite formula. For $j=0$ the marked points form the entire distinguished cycle. Among the $(p-1)!\,p!$ choices, precisely $(p-1)!^2$ give two $p$-cycles. These are the only double counts when adding the $p!$ permutations fixing every marked point, the $D_p$ permutations, and the distinguished-cycle terms for $0\le j<p$. Therefore
$$a(p)=D_p+p!-(p-1)!^2+(p-1)!\sum_{j=0}^{p-1}\binom pj^2(p-j)!.$$
The first term already counts permutations with two mixed cycles; none of the distinguished-cycle terms for $j>0$ can have a second $p$-cycle because they have a marked fixed point. For $p=2,3,5,7$ the formula gives respectively $10,108,109200,983324160$.

Heinz's original entry supplies an exact general cycle-counting algorithm. Niemeyer and Praeger analyze related probabilities for a permutation whose order divides a given integer; their principal asymptotics require the order condition on every point and the exponent at least the degree. The sharp subsequence here allows arbitrary permutations on the unconstrained points outside the distinguished cycle. [Niemeyer and Praeger, *On permutations of order dividing a given integer*](https://arxiv.org/abs/1702.07406)
