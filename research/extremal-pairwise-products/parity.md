# Two second-order constants for Schoenfield’s extremal product sequence

Write $m=n-1$ and $N=2^m$. For the minimum $a(n)$ in Jon E. Schoenfield’s A259762, the two limits are
$$
\frac{eN-a(n)}{\sqrt N}\longrightarrow
\begin{cases}
3e/2,&m\text{ even},\\
\sqrt2\,e,&m\text{ odd}.
\end{cases}
$$
The distinction comes from the fractional parts at the first few steps after the excess over the smallest entry reaches order $\sqrt N$. This refines the [first-order limit](limit.md) and [square-root error bounds](second-order.md) for the extremal sequence. Schoenfield supplied the exact one-dimensional recurrence. The conjecture about realization of arbitrary pair-product orderings is a separate question. [OEIS A259762](https://oeis.org/A259762) · [Registered ordering conjecture](https://github.com/lefttosolve2/open-math-agents/pull/73853).

## Locating the minimizing bottom

For integer bottom $x\ge1$, write $b_0=x$ and $b_{i+1}=\lfloor b_i^2/x\rfloor+1$. Then $a(n)=\min_x b_m$. Set $d_i=b_i-x$, so $d_{i+1}=2d_i+1+\lfloor d_i^2/x\rfloor$ and $d_i\ge2^i-1$.

Every sequence of minimizing bottoms satisfies $x/N\to1$. Indeed, iteration after the first $s\ge1$ steps gives
$$
b_m\ge x(1+(2^s-1)/x)^{N/2^s},\qquad m>s.
$$
The choice $x=N$ gives $a(n)\le eN$ by $(b_{i+1}+1)/x\le ((b_i+1)/x)^2$. Thus a minimizer has $x/N\le e$. Taking $s=1$ and keeping the quadratic binomial term gives $a(n)\ge \binom{N/2}{2}/x$, so $x/N$ is bounded below by a positive constant for large $m$. On any subsequence with $x/N\to u>0$, the displayed lower bound gives $u\exp((1-2^{-s})/u)\le e$ for each fixed $s$. Letting $s\to\infty$ gives $u\exp(1/u)\le e$. This function has its unique minimum $e$ at $u=1$, proving the claim.

## The accumulated rounding loss

Fix either parity of $m$, and write $t=\lfloor m/2\rfloor$, $r=2^t$, $c=N/r^2\in\{1,2\}$ and $q=N/r=cr$. Consider any sequence of bottoms with $x/N\to1$. For large $m$, $(2^{t-1}-1)^2<x$, so $d_i=2^i-1$ up to and including $i=t$. For each fixed $j\ge0$ the recurrence then gives
$$
d_{t+j}=2^j r+O_j(1),\qquad d_{t+j}^2/x\longrightarrow 4^j/c.
$$
Indeed, the squared term divided by $x$ is bounded at each of these fixed steps.

Put $Y_i=(b_i+1)/x$ and let $\{v\}=v-\lfloor v\rfloor$. Exact subtraction gives
$$
Y_{i+1}=Y_i^2-E_i/x,\qquad
E_i=\{d_i^2/x\}+(2d_i+1)/x .
$$
Uniformly for $0\le i\le m$, we have $1\le Y_i\le(1+1/x)^N\le e^{N/x}$, hence $0\le E_i\le C$ for an absolute $C$ once $x/N$ is close to one. Define the weighted sum
$$
H_m=\sum_{j=0}^{m-t-1}2^{-j-1} E_{t+j}/Y_{t+j}^{\,2}.
$$
Taking logarithms in the exact recurrence and iterating from $Y_t=1+r/x$ gives
$$
\log Y_m=q\log(1+r/x)-\frac qx H_m+O(q/x^2).
$$
The remainder follows from the uniform quadratic error in $\log(1-v)=-v+O(v^2)$ with $0\le v\le C/x$; the unnormalized weights sum to $q-1$. Taylor expansion of the first logarithm now gives
$$
\log Y_m=\frac Nx-\frac{Nr}{2x^2}-\frac qxH_m
             +O(qr^3/x^3+q/x^2).
$$
The two subtracted terms are $O(1/r)$, and the remainder is $O(1/r^2)$. Exponentiating, using $x/N\to1$ and $H_m=O(1)$, yields
$$
 b_m=x e^{N/x}-\frac{er}{2}-eqH_m+o(r). \tag{1}
$$

For fixed $j$, $Y_{t+j}\to1$ and $(2d_{t+j}+1)/x\to0$. Every fractional part is less than one. If $c=2$ and $j=0$, the argument tends to $1/2$ and hence its fractional part tends to $1/2$. The total contribution from $j\ge J$ is at most $C2^{-J}$, regardless of the bottom in the sequence. It follows that
$$
\limsup H_m\le h_c,\qquad h_1=1,\qquad h_2=\tfrac12\cdot\tfrac12+\sum_{j\ge1}2^{-j-1}=\tfrac34 .
$$
Apply (1) at minimizing bottoms. The real term $xe^{N/x}$ is always at least $eN$, so $\limsup (eN-a(n))/r\le e(1/2+ch_c)$.

## Attaining the largest rounding loss

Choose the integer $x=N+\lfloor N^{2/3}\rfloor$. With $u=x/N$, Taylor expansion of $u e^{1/u}$ at its stationary point $1$ gives $xe^{N/x}=eN+O(N^{1/3})=eN+o(r)$. For each fixed $j$ the previous bound on $d_{t+j}$ gives the signed approximation
$$
\frac{d_{t+j}^2}{x}
 =\frac{4^j}{c}\left(1-N^{-1/3}+O_j(N^{-1/2})\right).
$$
When $4^j/c$ is an integer the ratio therefore approaches that integer from strictly below, so its fractional part tends to one. The only other case is $c=2$, $j=0$, with limit $1/2$. The same geometric tail bound proves $H_m\to h_c$ for this single choice of bottoms. Since $a(n)\le b_m(x)$, formula (1) gives the matching lower limit for the deficit. Finally $\sqrt N=\sqrt c\,r$, giving the two stated constants.
