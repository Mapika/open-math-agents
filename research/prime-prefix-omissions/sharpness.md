# Three omitted terms are necessary infinitely often

In Ron Gordon’s prime-prefix problem, the conjectured uniform bound is sharp even after discarding any finite number of inputs. More quantitatively, if $T(X)=\#\{n\le X:a(n)=3\}$, then
$$
\liminf_{X\to\infty}\frac{T(X)}{\sqrt{X\log X}}\ \ge\ \frac12 .
$$
Here $a(n)$ is the minimum number of omissions and the list starts with 1 followed by the primes. [Gordon’s sequence](https://oeis.org/A395056) · [eventual upper bound](proof.md)

Write $S_k=1+p_1+\cdots+p_k$. For three successive odd primes $u=p_{k-1}<p=p_k<q=p_{k+1}$ with $u\ge5$, put $g=p-u$. Consider every even $t$ with $2\le t\le g-4$ and set $n=S_{k-1}+t$. Both $d=p-t$ and $d-2$ lie strictly between $u$ and $p$, so neither is prime. They are odd and greater than 3.

A prefix ending before $p$ has sum below $n$. In the prefix ending at $p$ the required deficit is $d$. An odd deficit this large cannot be omitted with one entry unless it is prime. If two distinct entries sum to $d$, one of them must be the only even entry, namely 2, so the other must be $d-2$. Both possibilities have been excluded.

For the prefix ending at $q$, the deficit is $q+d$. Omitting $q$ leaves the unrepresentable single entry $d$. Without $q$ the two largest available entries sum to $p+u$, strictly below $q+p-t$ since $t\le p-u-4<q-u$. In any still later prefix, even deletion of its two largest entries leaves at least $S_k>n$. We have exhausted every possible prefix. Thus $a(n)\ge3$, and the [eventual theorem](proof.md) makes this an equality for all sufficiently large such $n$.

The different blocks give disjoint inputs. Each gap contributes $\max(0,g/2-2)$ choices. Summing through $p_K$ and using $\sum (p_k-p_{k-1})=p_K-O(1)$ gives
$$
T(S_K)\ \ge\ p_K/2-2K-O(1).
$$
The prime number theorem gives $p_K\sim K\log K$, $S_K\sim K^2\log K/2$ and $S_{K+1}\sim S_K$. For $S_K\le X<S_{K+1}$, monotonicity now gives the stated liminf. In particular $\limsup_{n\to\infty}a(n)=3$. The same construction gives arbitrarily long strings $n,n+2,\ldots,n+2j$ all requiring three omissions, since the gaps between primes are unbounded.
