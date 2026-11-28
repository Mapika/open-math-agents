# Box trading within one trade of optimum at prime orders

Let $T(n)$ be the least number of exchanges of two box contents that take every one of $n$ tokens to every one of the $n$ boxes. Let $\pi(x)$ count the primes through $x$. Then
$$
\liminf_{x\to\infty}
\frac{\#\{n\le x:\ n\text{ prime},\ T(n)\le \binom n2+1\}}{\pi(x)}
\ \ge\ \frac{2459}{2816}.
$$
The proportion is at least 87.32% in this lower-density sense. Every schedule uses at least $\binom n2$ exchanges, by the incidence count in [JetfiRex's question](https://mathoverflow.net/questions/510979).

The [exact construction](trading_box_quarter_family.md) attains the lower bound for $n\equiv1\pmod4$. For $n\equiv3\pmod4$, write $h=(n-1)/2$. The [single-divisor theorem](trading_box_single_divisor.md) gives the one-extra bound if any of $3,5,7$ divides $h$, including its small boundary cases.

We show that, apart from a set of primes of relative density zero, any divisor $u\in\{11,19,23\}$ of $h$ suffices as well. The incidence minimum is attained at each of these three local orders. Consider the primes $v\equiv329\pmod{660}$. These satisfy $v\equiv1\pmod4$ and $v\equiv-1\pmod{3\cdot5\cdot11}$. Consequently $\gcd(u-1,v-1)=2$ for every indicated $u$, and $u$ and $v$ are distinct primes. If both divide $h$, then $uv\mid h$ and the quotient $h/(uv)$ is odd. The [nonconsecutive-divisor construction](trading_box_balanced_divisors.md) now applies. [Order 11 certificate](trading_box_schedules.cert) · [Orders 19 and 23](trading_box_sparse.cert)

It remains to see how often such a $v$ is available. Fix any finite set $S$ of primes $v\equiv329\pmod{660}$. Among odd primes $n$, the condition $v\mid (n-1)/2$ is equivalent to $n\equiv1\pmod v$. By the Chinese remainder theorem and the prime number theorem in arithmetic progressions, the relative natural density of primes $n$ avoiding this residue for every $v\in S$ is
$$\prod_{v\in S}\left(1-\frac1{v-1}\right).$$
Since $\gcd(329,660)=1$, partial summation of the prime number theorem in that progression gives $\sum_{v\equiv329\ (660),\ v\text{ prime}}1/(v-1)=\infty$. The finite products can therefore be made arbitrarily small. The set of primes lacking a suitable $v$ has upper relative density zero. This argument applies the prime number theorem only with each finite modulus held fixed.

Outside that exceptional set the bound holds unless $n\equiv3\pmod4$ and $n\not\equiv1\pmod r$ for every $r\in\{3,5,7,11,19,23\}$. Ignoring the finitely many primes dividing the modulus, this last set has relative density
$$
\frac12\cdot\frac12\cdot\frac34\cdot\frac56
\cdot\frac9{10}\cdot\frac{17}{18}\cdot\frac{21}{22}
=\frac{357}{2816}.
$$
Taking the complement proves the claim. Other prime orders may also admit such schedules.

## Independent internal review

The reviewer checked the local hypotheses, all residue factors, and the treatment of the infinite family of divisors. In particular, bounding the exceptional set by every fixed finite-product avoidance set suffices for upper density zero. No interchange between a growing modulus and a prime-counting limit is required.
