# An elementary family for Shevelev's conjecture

There are infinitely many terms of OEIS A185099 of the form $k=pq^2$ for distinct primes $q<p$. The base-four digit argument gives a different family, twice a prime, of relative density $1/2$. The present proof uses only the divergence of the sum of reciprocal primes and an exact count for two prime factors. [Shevelev's question](https://oeis.org/A185099) · [Digital proof](https://github.com/Mapika/open-math-agents/blob/22bbdd4f6363efaf0d1dc9f053fe6f4d38c678aa/research/shevelev-infinitary-product/shevelev.md)

**Nearby prime pairs.** For every threshold $T$ there are primes $T<q<p$ with $16(p-q)^2\le q$. Otherwise the map $u\mapsto j=\lfloor\sqrt{1024u}\rfloor$ is injective on primes beyond some $T$. Indeed, two primes $q<p$ with the same image satisfy
$$
1024(p-q)< (j+1)^2-j^2=2j+1,
\qquad j^2\le1024q.
$$
By integrality $512(p-q)\le j$, giving even $256(p-q)^2\le q$. Injectivity would imply $\sum_{p>T}1/p\le 1024\sum_{j\ge1}1/j^2<\infty$, contradicting Euler's theorem.

**Exact count.** Write $Y=q^2$ and assume $p<Y<p^2$. The infinitary divisors of $pY$ are $1,p,Y,pY$, since the prime exponents 1 and 2 each have a single binary digit set. Their sum is $(p+1)(Y+1)$. For a positive $m<pY$, its $p$-adic valuation is at most two because $pY<p^3$. Its $q$-adic valuation is at most three because $pY<Y^2=q^4$. Disjoint valuation bits exclude exactly the numbers divisible by $p$ but not $p^2$, and those divisible by $Y$. Among the $pY-1$ candidates there are $Y-1$ multiples of $p$ and $p-1$ multiples of $Y$, with no intersection. Restoring the multiples of $p^2$ adds $\lfloor Y/p\rfloor$ because $p$ does not divide $Y$. Thus the count equals
$$
I(pY)=(p-1)(Y-1)+\lfloor Y/p\rfloor.
$$

**Positive excess.** Take a pair as above with $q>16$, write $g=p-q$, $s=q-g$ and $r=g^2$. Then $Y=sp+r$. Since $16g^2\le q$, we have $r<p$, $s\ge r+4$, and $p\le2q$. Also $p<q^2<p^2$. The exact formulas give
$$
I(pY)(p+1)(Y+1)-(pY)^2
=Y(s-r)-p^2+s(p+1)+1
\ge 4Y-p^2+1>0.
$$
As $q$ can exceed any threshold, this supplies arbitrarily large terms.
