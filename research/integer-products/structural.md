# Two unrestricted families in Sigg's conjecture

Let $2\le a\le b$ and suppose $(3+1/a)^m(3+1/b)^k$ is an integer with $m,k>0$. The following conditions each suffice for Sigg's five-pair classification, with no size bound on either denominator:

* $b$ divides $3a+1$. In particular the result holds whenever $b$ is squarefree.
* $b$ and $3a+1$ are positive powers of the same integer. In particular the result holds whenever $3a+1$ is a prime power.

All five proposed pairs satisfy the second condition. Consequently the original conjecture is equivalent to the assertion that the larger denominator and the numerator $3a+1$ associated to the smaller denominator are always multiplicatively dependent. Among squarefree larger denominators, the only pairs are $(2,7)$ and $(4,13)$.

**Divisor case.** Put $A=3a+1$ and $D=3b+1$. By Sigg's cross-divisibilities, every prime divisor of $b$ divides $A$, and every prime divisor of $a$ divides $D$. No denominator is divisible by 3. Suppose $A=tb$. Since $a\le b$, $t\le3$, and $3\nmid A$ gives $t=1$ or 2. We have
$$
 tD=9a+3+t.
$$
Thus every prime factor of $a$ divides $3+t$. If some prime factor $q$ of $b$ does not divide $t$, then $v_q(A)=v_q(b)>0$, and $b^k\mid A^m$ forces $k\le m$. So $a\mid D$ and $a\mid3+t$. In particular $a\le5$. If there is no such $q$, we must have $t=2$, $b$ a power of 2 and $a$ a power of 5. The accompanying exact classifications for $a\le10\,000$ and for denominators supported on $\{2,5,7,13\}$ now give the five-pair conclusion. If $b$ is squarefree then $b\mid A$, since each of its prime factors divides $A$. The same reasoning directly forces $a\le5$ in this case: if $t=2$ and all primes of $b$ divide $t$ then $b=2$, implying $a\le2$. Testing $2\le a\le5$, $a\le b\le3a+1$ gives precisely $(2,7)$ and $(4,13)$.

**Common-power case.** Suppose $A=x^h$, $b=x^j$ for $x\ge2$ and $h,j\ge1$. If $j<h$ then $b\mid A$ and the previous argument applies. Otherwise $A\mid b$, and comparing at any prime dividing $x$ gives $k\le m$. Hence $a\mid D$. Write $r=j\bmod h$. As $x^h\equiv1\pmod a$, $a\mid3x^r+1$. Put $t=(3x^r+1)/a$. We have $x^r\le(3a+1)/2$ and $a\ge2$, giving $1\le t\le5$. The exact identity
$$
 t x^h-9x^r=t+3
$$
implies $x^r\mid t+3$. Thus $x^r\le8$ and $a\le25$, a range already covered by the accompanying certificate. If $3a+1$ is a power of a prime $q$, the support condition $b^k\mid A^m$ forces $b$ to be a power of the same $q$. Conversely the five pairs have $(A,b)=(7,7),(7,49),(13,13),(13,13^3),(16,8)$, all common powers. This proves the equivalence.

The argument also applies to any fixed positive integer $d$ in place of 3, giving effective finiteness in both families. In the divisor case $t=(da+1)/b\le d$ and $t(db+1)=d^2a+d+t$. A prime of $b$ outside $t$ gives $a\mid d+t$; otherwise the supports of $a,b$ lie among the primes up to $2d$. In the common-power case with $j\ge h$, one has $a\mid dx^r+1$ and $t=(dx^r+1)/a\le d(d+1)+1$. Now $x^r\mid t+d$, so $a\le d(t+d)+1$. The effective fixed-denominator and fixed-support finiteness theorems in the accompanying proof finish both cases. Sigg's original computation imposed a bound on total exponent. [Original problem and cross-divisibilities](https://oeis.org/A356275)
