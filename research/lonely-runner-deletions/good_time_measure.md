# How long deleted speeds leave the remaining runners lonely

**STATUS: PARTIAL.** Write $D$ for a nonempty set of deleted speeds, $B=\max D$, and $M\ge2B$. Let $V=[M]\setminus D$, $F(t)=\min_{v\in V}\|vt\|$, and $h_q$ be the smallest positive $h$ for which $hq\notin D$. Write $[x]_+=\max(0,x)$ and let $\mu$ be normalized Lebesgue measure on the circle.

At every $z\ge 1/(M+1)$ the exact time spent above $z$ is

$$
\mu\{t:F(t)>z\}
=2\sum_{q\in D}\ \sum_{\substack{M-q<w\le M\\ \gcd(w,q)=1}}
 \frac{1}{qw}\left[1-z\left(q+\frac{w}{h_q}\right)\right]_+ .
$$

For any fixed nonempty $D$ and fixed $\theta\ge1$ it follows that

$$
\lim_{M\to\infty}M\mu\{t: M F(t)>\theta\}
= 2\sum_{q\in D}\frac{\varphi(q)}q
\left[1-\frac{\theta}{h_q}\right]_+ .
$$

Here is the proof. [Zhang’s single-hole windows](https://arxiv.org/html/2608.13599v3) and the [multiple-deletion formula](multiple_deletions.md) give the relevant centers $a/q$ in reduced form. On the right half of such a window set $t=(a+x)/q$, $0\le x\le1/(M+1)$. The gap there is $\min(h_qx,(1-wx)/q)$, with $w$ the maximal representative of $aw\equiv-1\pmod q$ from $[M]$. Thus the interval of good $x$ is bounded by $z/h_q$ and $(1-qz)/w$. The latter is at most $1/(M+1)$ because $qz\ge q/(M+1)$ and $w\ge M+1-q$. Its length in $t$ is exactly one summand before the leading factor of two.

Distinct reduced centers with denominators $q,s\in D$ have circular distance at least $1/(qs)$. Their window radii sum to $(q+s)/(qs(M+1))<1/(qs)$ since $q+s\le 2B\le M$. The two halves of a single center also have disjoint interiors, including the center zero on the circle. Reflection gives identical total length for left and right halves. The Dirichlet argument in the companion proof accounts for every time with gap greater than $1/(M+1)$. Summation gives the exact identity, including the threshold itself.

At $z=\theta/M$ the ratio $w/M$ tends uniformly to one as $w$ ranges over the last $q$ integers for each fixed $q$. Multiplication by $M$ and passage to the limit in the finite sum gives the displayed limit, including the breakpoints $\theta=h_q$. The number of terms for a given $q$ is $\varphi(q)$, also for $q=1$.
