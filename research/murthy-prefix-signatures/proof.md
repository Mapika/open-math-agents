# Prescribing a decimal prefix and preserving every prime exponent

For every positive integer $n$, there is an $n$-digit integer beginning with the digits of $n$ whose multiset of prime exponents equals that of $n$. This answers the nonvanishing question posed in 2003 by Amarnath Murthy. The source gives initial least witnesses, extended by Sascha Kurz and Sean A. Irvine. The construction below preserves the prime and exponent of every factor except one. [A086558](https://oeis.org/A086558) · [registered statement](https://github.com/lefttosolve2/open-math-agents/pull/53585).

Let $d$ be the number of decimal digits of $n$, put $L=n10^{n-d}$, and choose any exact prime power $p^e\parallel n$. Write $u=n/p^e$ and $x=p\,10^{(n-d)/e}$, so that $u x^e=L$. Our witnesses have the form $uq^e$ for a prime $q>n$. For $n\ge32$ every choice of $p$ works.

Let $k=\lfloor\log_2 n\rfloor\ge5$. We have $d\le k$ since $10^k>2^{k+1}>n$ for $k\ge5$, and $e\le k$. The inequalities $k(k+1)\le 2^k$ and $6k+\lfloor k/2\rfloor\le2^k$ hold for $k\ge6$ by induction (the first also holds at 5). For $k\ge6$, $d\le\lfloor k/2\rfloor$ because $10^{\lfloor k/2\rfloor}>2^{k+1}$; this follows at 6 and 7 and then increases by a factor 10 for every factor 4 on the right. For $k=5$, $d=2$ and $n-d\ge30$. These bounds give both $n-d\ge ed$ and $n-d\ge6e$. Consequently $x>n$ and $x\ge 2\cdot 10^6$. Also $d\le n/2$, hence $\log x\ge (n-d)\log(10)/e>n/e$.

Dusart's Proposition 6.8 gives a prime $x<q\le x(1+1/(25\log^2 x))$ whenever $x\ge396738$. Since $e^3\le4\cdot2^e\le4n$ (check $1\le e\le4$ and use $(1+1/e)^3<2$ thereafter), we have
$$
 e\log(q/x)\le \frac{e}{25\log^2x}<\frac{e^3}{25n^2}\le\frac4{25n}<\log(1+1/n).
$$
The final inequality follows from $\log(1+t)\ge t/(1+t)$ for $t\ge0$. Therefore $L<uq^e<(n+1)10^{n-d}$. This is exactly the desired decimal interval, including when $n$ consists entirely of nines. As $q>n$, the replacement preserves the multiset of exponents. [Dusart, *Estimates of some functions over primes without R.H.*, Proposition 6.8](https://arxiv.org/abs/1002.0442).

For $n=1$ take 1. For $2\le n<32$ the accompanying finite certificate lists $n,p,e,q,uq^e$ with their two decimal inequalities, and the accompanying PARI/GP script regenerates the list with proven primality and both factorizations. These finite witnesses need not be the least ones.

There are in fact $\gg n/(\log n)^3$ distinct witnesses of this one-factor form in the prescribed interval, uniformly for every choice of $p\mid n$ as $n\to\infty$. Apply Proposition 6.8 repeatedly starting at $x$. Each new prime increases the logarithm by at most $1/(25\log^2 x)$. Hence taking any positive number of steps strictly smaller than $25\log^2(x)\log(1+1/n)/e$ stays within the interval after exponentiation. That upper bound is at least $25n^2/((n+1)e^3)$, and $e\le\log_2 n$. The least witness also satisfies $0\le \log(a(n)/L)\le e^3/(25n^2)$ for $n\ge32$.
