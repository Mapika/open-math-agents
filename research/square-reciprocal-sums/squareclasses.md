# Growth of the squareclass of a reciprocal power sum

For an integer $s\ge1$ and $n\ge1$, write
$$
H_n^{(s)}=\sum_{k=1}^n k^{-s}=D_s(n)r^2,
\qquad D_s(n)\text{ a positive squarefree integer},\quad r\in\mathbb Q_{>0}.
$$
This specifies $D_s(n)$ uniquely: in a reduced fraction $u/v$ it is the squarefree part of $uv$.

**Theorem.** There is an effectively computable absolute $\delta>0$ such that for every fixed $s\ge1$ and all sufficiently large $n$ (effectively in $s$),
$$
D_s(n)> n^\delta/4.
$$
For even $s$, the bound already holds uniformly in $s$ whenever $n$ is sufficiently large in absolute terms and $D_s(n)>1$. In particular the squarefree representative of $1+1/4+\cdots+1/n^2$ grows at least as a fixed power of $n$. For order two the [complete square classification](proof.md) eliminates $D_2(n)=1$ at every $n\ge4$.

### A uniform prime in a dyadic interval

There are effectively computable absolute constants $X_0$ and $\delta>0$ such that for all $x\ge X_0$, every $2\le q\le x^\delta$ and every unit $a\bmod q$, the interval $(x/2,x]$ contains a prime congruent to $a\bmod q$.

Here are the details of the uniformity needed from Thorner and Zaman's Theorem 1.1. Take $h=x/2$ and $\epsilon=1/100$, and initially restrict $\delta\le1/100$. In their sufficient condition (1.8) take $\delta_1=\delta_2=1/100$: $h\ge x^{1-\delta_1}$ for sufficiently large $x$ and $\delta_1+3\delta_2/2<1-32/37-\epsilon$. Thus the hypothesis $\lambda h/\varphi(q)\ge x^{\theta+\epsilon}$ holds, including in the exceptional-zero case. Their estimate for the prime log-sum has positive main term $\lambda h/\varphi(q)$ and a relative error. For this $h$ the denominator in its exponential error bound is $\log q+O(1)+(\log x)^{2/5}(\log\log x)^{1/5}$. For any fixed $\delta>0$ and all sufficiently large $x$ this is at most $2\delta\log x$. If $C,c>0$ are the effective constants in the relative error for the chosen $\epsilon$ (take the worse of the two values of $\theta$), choose $\delta$ small enough that $C\exp(-c/(2\delta))<1/2$. The log-sum is positive. This is a direct application of the published theorem. [Thorner and Zaman, Theorem 1.1 and (1.8)](https://arxiv.org/pdf/2108.10878)

### Recovering the squareclass from a single pole

For every prime $n/2<p\le n$, the only multiple of $p$ among the summation indices is $p$. Clearing its pole gives
$$p^s H_n^{(s)}\equiv 1\pmod p.$$
All reductions of rationals here take place after their denominators have been made prime to $p$. In particular $v_p(H_n^{(s)})=-s$.

For odd $s$, $p$ divides $D_s(n)$, and Bertrand's theorem gives $D_s(n)\ge p>n/2$ for sufficiently large $n$. For even $s$, $p$ does not divide $D_s(n)$ and $p^s H_n^{(s)}=D_s(n)(p^{s/2}r)^2$. The factor $p^{s/2}r$ is a $p$-adic unit. Thus every odd prime in $(n/2,n]$ satisfies $(D_s(n)/p)=1$.

Suppose $D=D_s(n)>1$. The quadratic field $\mathbb Q(\sqrt D)$ has positive fundamental discriminant $q=D$ if $D\equiv1\pmod4$ and $q=4D$ otherwise. Its nonprincipal quadratic character has value $-1$ on some unit $a\bmod q$ and agrees with $(D/p)$ on odd primes prime to $q$. If $4D\le n^\delta$, the uniform prime result supplies a prime in $(n/2,n]$ with that value $-1$. This contradicts the previous paragraph. Hence $D>n^\delta/4$ whenever $D>1$.

It remains to exclude $D=1$ eventually for each fixed even $s$. The integer $T=2^s+1$ lies strictly between the consecutive squares $(2^{s/2})^2$ and $(2^{s/2}+1)^2$. Its squarefree part therefore gives a nonprincipal quadratic character of fixed conductor. The prime number theorem in fixed progressions puts a prime with $(T/p)=-1$ in $(n/3,n/2]$ for all sufficiently large $n$. Take $n>3T$ as well, so none of these primes divides the square factor of $T$. The cutoff is effective, for example by using the explicit fixed-modulus estimates in Bennett, Martin, O'Bryant and Rechnitzer. For such a prime,
$$ (2p)^s H_n^{(s)}\equiv 2^s+1\pmod p,$$
as only $p$ and $2p$ contribute. The left side would be a square modulo $p$ if $D=1$. This proves the theorem. [Explicit bounds for primes in arithmetic progressions](https://arxiv.org/abs/1802.00085)

The original problem concerns order two and the single class $1$. Jagy's numerator valuations and Hurst's finite computation are recorded in the [2014 discussion](https://math.stackexchange.com/q/997604). The bound here concerns the squarefree part of the product of the reduced numerator and denominator, and treats every fixed positive integral order.
