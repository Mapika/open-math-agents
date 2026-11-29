# The common growth rate of Wiseman’s two prime-index sequences

Gus Wiseman conjectured in 2020 that the ratio of the corresponding terms of A331912 and A331784 tends to one. We prove that **each sequence has $n$th term asymptotic to $n\log\log n$**. Equivalently each set has counting function asymptotic to $x/\log\log x$. All logarithms are natural. [Wiseman’s distinct-index rule](https://oeis.org/A331912) · [Multiplicity rule](https://oeis.org/A331784).

Fix either rule. Write $S$ for its set of positive integers, $s_j$ for the $j$th term starting at $j=1$, $A(x)=\#(S\cap[1,x])$, $p_j$ for the $j$th prime, and $P=\{p_j:j\in S\}$. Because $j<p_j$, all indices of prime factors of a candidate $n$ precede $n$. The greedy rule therefore says exactly that $n$ has at most one factor from $P$, counted without or with multiplicity respectively. A skipped candidate remains disallowed as new terms are accepted. Both sets contain all primes, so $j\le s_j\le p_j$. In particular $\log s_j\sim\log j$ by the prime number theorem.

## How often a marked prime can occur

Set $H(x)=\sum_{p\in P,\,p\le x}1/p$ and $V(x)=\prod_{p\in P,\,p\le x}(1-1/p)$. First $H(x)\to\infty$. Otherwise the positive integers avoiding all of $P$ have positive density: avoiding the primes up to $y$ has density $V(y)$ by periodicity, and a union bound for the remaining primes costs at most $\sum_{p\in P,p>y}1/p$. Since these avoiding integers belong to $S$, we would have $s_j=O(j)$. But $\sum_j1/p_{s_j}$ then diverges by $p_m\sim m\log m$, giving a contradiction.

Next $A(x)=o(x)$. For each fixed $y$ the upper density of $S$ is at most the periodic density of integers divisible by at most one distinct member of $P$ up to $y$. That density is $V(y)(1+\sum_{p\in P,p\le y}1/(p-1))$. It tends to zero since the sum is $H(y)+O(1)$ and $V(y)\le e^{-H(y)}$. In particular $P$ itself has relative density zero among primes, since $\#\{p\in P:p\le x\}=A(\pi(x))$. Thus for each fixed $0<a<1$,
\[
H(x)-H(x^a)=o(1),\qquad V(x^a)/V(x)\to1.\tag{1}
\]
For the first assertion apply partial summation using $\#\{p\le t:p\in P\}=o(t/\log t)$ throughout $[x^a,x]$; the integral of $1/(t\log t)$ there equals $\log(1/a)$. The product assertion follows from the convergent sum of reciprocal prime squares. Also $V(x)\sim C e^{-H(x)}$ for the finite positive constant $C=\prod_{p\in P}(1-1/p)e^{1/p}$.

Let $B(x)$ count integers avoiding every prime of $P$. Wirsing’s mean-value theorem for nonnegative multiplicative functions gives
\[
B(x)\sim xV(x).\tag{2}
\]
Indeed the indicator is completely multiplicative, has prime average one relative to all primes, and its prime-power values are bounded by one. In Wirsing’s product formula the exponent is $1$, so the front factor is $e^{-\gamma}x/\log x$. The local factors are $(1-1/p)^{-1}$ off $P$ and one on $P$; Mertens’s product theorem gives (2). In the version of Wirsing’s 1967 Satz 1.1 restated in Elliott’s §2, partial summation gives the required prime sum $\sum_{q\le x} f(q)\log(q)/q\sim\log x$ over primes. Boundedness by one gives both the convergent sum over higher prime powers and the auxiliary $O(x/\log x)$ sum over all prime powers. This invocation requires no rate for the zero relative density of $P$. [Montgomery and Vaughan, Chapter 6, discussion of Wirsing’s theorem](https://personal.science.psu.edu/rcv4/personal/Publications/MNTI/06.0_pp_35_75_The_elementary_theory_of_arithmetic_functions.pdf) · [Elliott, multiplicative function mean values](https://arxiv.org/abs/1603.03813).

For the multiplicity rule one has $A(x)=B(x)+\sum_{p\in P,p\le x}B(x/p)$. For the distinct rule one additionally sums $B(x/p^r)$ over $p\in P,r\ge2,p^r\le x$. In the first sum the range $p\le\sqrt x$ contributes $(1+o(1))xV(x)H(x)$ by (1) and (2), uniformly since $x/p\ge\sqrt x$. For $p>\sqrt x$ sum first over the avoiding cofactor $m\le\sqrt x$. The prime number theorem upper bound gives $\pi(x/m)\ll x/(m\log x)$ there, and the cofactor harmonic sum satisfies
\[
\sum_{m\le\sqrt x,\, m\text{ avoids }P}\frac1m
\le\prod_{q\le\sqrt x,\,q\notin P\text{ prime}}(1-1/q)^{-1}
\ll(\log x)V(\sqrt x).
\]
Thus large primes contribute $O(xV(x))$. Higher powers $p^r\le\sqrt x$ also contribute $O(xV(x))$ by $\sum_{p,r\ge2}p^{-r}<\infty$ and uniformity in (1)–(2). For $p^r>\sqrt x$ the trivial bound gives $O(x^{7/8})$, using $p^{-r}\le x^{-1/8}p^{-3r/4}$ and the convergence of $\sum_{p,r\ge2}p^{-3r/4}$. This is negligible since $V(x)\gg1/\log x$ by Mertens. In both cases, therefore,
\[
A(x)\sim C x H(x)e^{-H(x)}.\tag{3}
\]

## Using the indices of the marked primes

Let $G(t)=\int_1^t e^u/u\,du$ for $t\ge1$. Then $G(t)\sim e^t/t$. At each sufficiently large marked prime $p_n$ the jump of $G(H(x))$ is asymptotic to
\[
\frac{e^{H(p_n)}}{H(p_n)p_n}
\sim\frac{C n}{A(n)p_n}
\sim\frac C{A(n)\log n}.
\]
The first expression follows by the mean-value theorem as the jump of $H$ is $1/p_n$. To obtain the second expression use $n\le p_n\le n^2$ eventually, so that (1) gives $H(p_n)-H(n)=o(1)$, and then apply (3). Summing the positive jumps at $n=s_j\le\pi(x)$ yields
\[
G(H(x))\sim C\sum_{2\le j\le A(\pi(x))}\frac1{j\log j}\sim C\log\log x.
\]
Here $A(s_j)=j$, $\log s_j\sim\log j$, and $\pi(\pi(x))\le A(\pi(x))\le x$ implies $\log\log A(\pi(x))\sim\log\log x$. The divergent comparison series justifies summing equivalent positive terms.

Finally (3) and $G(H)\sim e^H/H$ give $A(x)/x\sim1/\log\log x$. Substitution of $x=s_j$ and $\log s_j\sim\log j$ gives $s_j\sim j\log\log j$. Both greedy rules obey the same asymptotic, proving Wiseman’s conjecture. The constant $C$ can differ between the rules; it cancels for each of them separately.
