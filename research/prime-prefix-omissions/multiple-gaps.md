# A logarithmic gain in the number of exact three-omission inputs

For Gordon’s prime-prefix sequence let $T(X)=\#\{n\le X:a(n)=3\}$. Then
$$
\liminf_{X\to\infty}\frac{T(X)}{\sqrt X\,(\log X)^{3/2}}\ \ge\ \frac1{16}.
$$
All logarithms are natural. To show the minimum is at most three, we use the [eventual three-omission theorem](proof.md). The count below improves the earlier [single-gap bound](sharpness.md).

Write $p_i$ for the $i$th prime and $S_i=1+\sum_{j\le i}p_j$. Fix large $K$, set $x=p_K$, and take $m=\lfloor(\log x)/2\rfloor$. For $m+4\le k\le K$, write $p=p_k$, $q=p_{k+1}$, $u=p_{k-m}$ and $L_k=p-u$. For each even $t$ with $2\le t\le L_k$, consider $n=S_{k-1}+t$. There are exactly $L_k/2$ candidates in the block. Blocks for different $k$ are disjoint.

The first sufficient prefix ends at $p$. Its deficit $d=p-t$ is odd and lies in $[u,p)$. At most two omissions require that $d$ itself be prime or that $d-2$ be prime: 2 is the only even source entry, and $u\ge7$. Each condition rules out at most $m+2$ choices of $t$ from our lower-bound count, since the primes in $[u-2,p]$ consist of at most one below $u$ and the $m+1$ primes from $u$ through $p$.

The prefix through $q$ has deficit $q+d\ge q+u>q$. A representation by at most two omissions must be a pair of distinct primes, **both** in $[u,q]$. Indeed each summand is at most $q$, so its partner is at least $u$. This interval contains just $m+2$ primes. Each pair determines at most one $t$, leaving at most $\binom{m+2}{2}$ additional exclusions. Any longer prefix still totals at least $S_k>n$ after deleting its two largest entries. Any earlier prefix is too short. The survivors consequently require at least three omissions, and the eventual upper bound makes their minimum exactly three apart from at most a fixed finite number of inputs.

Summing over blocks, with $m\sim (\log x)/2$, yields
$$
T(S_K)\ \ge\ \tfrac12\sum_{k=m+4}^K (p_k-p_{k-m})
   -K\left[\tbinom{m+2}{2}+2(m+2)\right]-O(1).
$$
The sum telescopes to the sum of the final $m$ primes up to $x$ minus $p_4+\cdots+p_{m+3}$. The final sum is $(1+o(1))mx$ since $p_{K-m}/p_K\to1$ by the prime number theorem and $m=o(K)$. The initial sum is at most $m p_{m+3}=o(mx)$. Using $K\sim x/\log x$, we obtain
$$
T(S_K)\ \ge\ (1/4-1/8-o(1))x\log x=(1/8-o(1))x\log x .
$$
Finally $S_K\sim x^2/(2\log x)$ and $S_{K+1}\sim S_K$. Uniformly for $S_K\le X<S_{K+1}$, one has $\sqrt{X}(\log X)^{3/2}\sim2x\log x$. Monotonicity of $T$ now gives the stated lower limit.
