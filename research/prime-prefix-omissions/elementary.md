# Infinitely many exact three-omission examples from prime gaps

For Gordon’s sequence, one can exhibit infinitely many inputs whose minimum is exactly three using only the infinitude of primes and elementary arithmetic.

Take two consecutive odd primes $u<p$ with $u\ge5$ and $p-u\ge6$. Starting with 1, let $S$ be the prefix sum ending at $u$. Put
$$
n=S+p-u-4 .
$$
The next prefix, ending at $p$, has deficit $u+4$. Omitting the distinct entries $1,3,u$ realizes this deficit exactly. Neither $u+4$ nor $u+2$ is prime because both are in the open gap $(u,p)$. Thus a single entry cannot realize $u+4$, and an odd sum of two entries would have to use the only even entry 2, leaving $u+2$.

If $q$ is the next prime after $p$, the deficit through $q$ is $q+u+4$. A pair containing $q$ would need the single entry $u+4$, and a pair avoiding $q$ totals at most $p+u<q+u+4$. In longer prefixes, deleting the two largest entries leaves at least $S+p>n$. Prefixes through $u$ or earlier total at most $S<n$. Hence the global minimum is exactly three.

Prime gaps of length at least six occur arbitrarily far out: for arbitrarily large $m$ the integers $m!+2,\dots,m!+m$ are consecutive composites. The corresponding witnesses lie in disjoint prefix intervals. For example, $u=23,p=29$ gives $n=103$, the first reported input requiring three omissions. [Original sequence](https://oeis.org/A395056)

The quantitative lower bound in the [prime-gap paper](sharpness.md) also has a proof independent of the ternary theorem. Write $g=p-u$. For each even $s$ with $4\le s\le g-2$, take $t=g-s$. Then $n=S+t$ falls in the same all-prefix obstruction as before: $t$ is even and $2\le t\le g-4$. If $s=a+b$ with distinct odd primes $a,b$, deleting $u,a,b$ from the prefix ending at $p$ gives exactly $n$. By Bertrand’s postulate $g<u$, so these entries are pairwise distinct. The almost-all binary Goldbach theorem gives all but $o(g)$ even $s\le g$ as two primes. Cases that admit only the diagonal representation belong to $\{2r:r\text{ prime}\}$ and contribute $o(g)$ as well. The only even sum using the prime 2 twice is 4. [Coppola–Laporta, corollary to Theorem 1](https://hdl.handle.net/11588/492654)

Summing over gaps up to $x=p_K$, the total missed count is $o(x)$. Indeed for any $\varepsilon>0$, gaps above a fixed $G(\varepsilon)$ each lose at most $\varepsilon g$ candidates, and all smaller gaps combined involve at most $G(\varepsilon)\pi(x)=o(x)$ candidates. Since the gap lengths telescope, this supplies at least $x/2-o(x)$ exact three-omission witnesses. The same change of variable $S_K\sim K^2\log K/2$ gives the lower limit $1/2$ on the $\sqrt{X\log X}$ scale.
