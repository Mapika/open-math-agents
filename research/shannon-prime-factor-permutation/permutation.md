# Shannon’s prime-factor window gives a permutation

Scott R. Shannon starts with 1, 2. Each later term is the least unused positive integer $m$ coprime to the preceding $\Omega(m)$ terms, where $\Omega$ counts prime factors with multiplicity. If fewer terms are available, use all of them. We prove every positive integer appears exactly once. For each fixed prime $p$, the indices $n$ for which $p$ divides $a(n)$ have natural density zero. Shannon reported that 32 and 48 had still not appeared after a million terms. The theorem applies to both. [Original conjecture and data](https://oeis.org/A356850) · [Registered statement](https://github.com/lefttosolve2/open-math-agents/pull/64907)

## Counting at a record

We use two estimates from the [proof of Shannon’s divisor-count variant](https://github.com/Mapika/open-math-agents/blob/8afcbe2cd2ea72e50c76a365b35ee3c94562fde5/research/shannon-coprime-permutation/permutation.md). For every fixed $k\ge1$ and sufficiently large $x$,

1. The number of positive $t\le x$ with $\Omega(t)\le k$ is $O_k(x(\log\log x)^{k-1}/\log x)$.
2. There are $\gg_k x(\log\log x)^k/\log x$ positive $t\le x$ with $\Omega(t)=k+1$ and all prime factors greater than $(\log x)^2$.

These are estimates about ordinary integers and so apply regardless of the sequence rule. The first follows by removing a largest prime factor. For the second, form the product of $k$ primes between $(\log x)^2$ and $x^{1/(4k)}$, then append a prime making the product fall in $(x/2,x]$. The cited proof gives both estimates and controls the multiplicity of these representations.

Let $x$ be the largest of the first $N$ terms. The sequence can continue indefinitely because a fresh prime larger than all earlier terms is always admissible. All terms are distinct, so $x\ge N$. For $N\ge3$ the maximum is reached after the seeds. At the step where $x$ was chosen, let $W$ be the product of the preceding $k+1$ terms, truncating at the start. Then $W\le x^{k+1}$. Deleting from the second count every $t$ sharing a prime factor with $W$ costs $O_k(x/\log x)$ terms. In fact $W$ has at most $(k+1)\log x/\log 2$ distinct prime divisors, and any relevant prime divides at most $x/(\log x)^2$ candidates.

Every surviving candidate has window length exactly $k+1$. At that step it was admissible if unused. Every such candidate below $x$ must therefore have appeared already, and $x$ itself belongs to the prefix. The second estimate, after deletion, bounds $N$ below by $\gg_k x(\log\log x)^k/\log x$. Divide the first estimate by this lower bound. For each fixed $k$, the fraction of indices in the prefix with $\Omega(a(n))\le k$ tends to zero.

## Why every integer appears

Among the remaining indices where $p\mid a(n)$ and $\Omega(a(n))>k$, successive indices must be farther than $k$ apart. Otherwise the later term would have been required to be coprime to the earlier one. The upper density of all multiples of $p$ along the sequence is therefore at most $1/(k+1)$. This holds for every $k$, proving density zero.

If a positive integer were missed, take the least such $m$. Since $1$ was a seed, $\Omega(m)\ge1$. After all smaller numbers have appeared, every block of $\Omega(m)$ consecutive terms must contain a term sharing a prime with $m$. Otherwise the next greedy choice would be $m$. The set meeting those blocks has lower density at least $1/\Omega(m)$, but it lies in the union of the density-zero sets for the finitely many primes dividing $m$. This contradiction proves the conjecture.

## Formal proof

The [Lean proof](Permutation.lean) uses the same record and spacing argument. To reuse the elementary counting estimates it uses $\Omega(m)\le\tau(m)\le2^{\Omega(m)}$, where $\tau$ counts divisors. The first inequality lets a divisor-bounded candidate fit in the available window. The second lets the density estimate for bounded divisor counts cover every candidate with bounded $\Omega$. The formal statement concerns positive indices, as in the source.

## Related work

For the related sequence A358277, xor2k used a prefix maximum and elementary prime estimates to prove its permutation conjecture. In that rule the previous term sets the next window, so selecting a prime makes the next window one term long. In the present sequence the candidate sets its own window. The uniform count after excluding prime factors of the recent terms addresses that difference. [xor2k’s earlier proof](https://github.com/lefttosolve2/open-math-agents/pull/73189)

The [growth theorem](distribution.md) determines what fraction of terms can stay below any fixed linear scale. It also gives the behavior of the inverse permutation.

## One hundred million terms

A direct computation finds that 32 and 48 are both absent from the first 100,000,000 terms. The largest term in that prefix is 164,283,229, and the final term is 56,919,051. The longest run of odd terms has length four. The only fixed points in this prefix are 1, 2, 3, 14 and 15. The proof above guarantees eventual appearances for 32 and 48; the computation leaves their first indices undetermined.

[verify-prefix.cpp](verify-prefix.cpp) reconstructs the sequence from the prime-factor window rule. Compile it with `g++ -O3 -std=c++20 verify-prefix.cpp -o verify-prefix` and run `./verify-prefix`. It uses about 1.2 GB of memory. A sieve counts prime factors with multiplicity. Candidate lists are ordered by value within each window length and pattern of small-prime divisibility. A conflict involving a small prime rules out the entire list. Every remaining candidate is checked by direct gcd against the required previous terms. The smallest admissible candidate across all lists is the next term. The program stops if it ever exhausts its finite search interval, so successful completion also verifies that its numerical cutoff did not change the sequence.

A second implementation tracked the last occurrence of each prime divisor and independently reproduced the prefix maximum, endpoint, longest odd run and both omissions. That implementation also matched all 16,384 terms of the source b-file. [Reference output](verified.txt) · [OEIS b-file](https://oeis.org/A356850/b356850.txt)
