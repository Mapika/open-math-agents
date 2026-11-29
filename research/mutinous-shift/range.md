# A verified range for Corneth’s prime-factor shift conjecture

Let $S$ send each prime factor of a positive integer to the next prime, preserving multiplicity. If $N=p^k c$ has largest prime factor $p$, with $k\ge1$ and $p\nmid c$, it is called mutinous when $p<c$. Corneth conjectured in 2017 that $S(N)$ is mutinous whenever $N$ is. [Corneth’s conjecture and definition](https://oeis.org/A027854) · [The shift](https://oeis.org/A003961)

**Theorem.** Put $K=70{,}500{,}000{,}000{,}000$. Corneth’s assertion holds for every mutinous $N$ with largest prime factor $p<K^2$, and in particular for every $N\le K^4$. More generally, the assertion for every $N$ follows from Legendre’s conjecture on primes between consecutive squares.

**The shift bound.** Each integer $s>1$ satisfies $S(s)>s$. The shift is completely multiplicative and $S(s)$ is odd. Thus $S(s)\ge s+2$ for every odd $s>1$. The cofactor $c$ in a mutinous number is composite since $c>p$ and every prime factor of $c$ is smaller than $p$. For odd $c$, factor $c=ab$ with $a,b>1$. Both factors are odd, so
$$
S(c)\ge(a+2)(b+2)=c+2(a+b)+4\ge(\sqrt c+2)^2.
$$
For even $c=2b$, complete multiplicativity gives $S(c)=3S(b)\ge 3(b+1)$. If $c\ge100$ then $c/2\ge5\sqrt c$, so $3(c/2+1)\ge(\sqrt c+2)^2$.

For each even $c$ from $4$ to $98$, the following table supplies a prime $q$ with $c<q<3(c/2+1)\le S(c)$. It suffices to check both endpoints of each row. [Short arithmetic verifier](verify_range.py)

| Even $c$ (inclusive) | $q$ |
|---|---:|
| 4 | 5 |
| 6–10 | 11 |
| 12–16 | 17 |
| 18–22 | 23 |
| 24–36 | 37 |
| 38–58 | 59 |
| 60–88 | 89 |
| 90–98 | 101 |

**Square-interval transfer.** Write $p'$ for the successor prime of $p$. The prime-successor map is strictly increasing on primes. Hence $S(N)=(p')^k S(c)$ has largest prime $p'$, with all its copies removed to leave $S(c)$. It suffices to find a prime $q$ satisfying $p<q<S(c)$, since $p'\le q$. The table does this for the small even cofactors. The analogous prime-gap obstruction for Meyers’ conjecture was recorded by Antti Karttunen in 2021. [A003961, comments](https://oeis.org/A003961)

For the remaining cofactors put $m=\lfloor\sqrt p\rfloor+1$. Then $p<m^2$ and $m+1\le\sqrt c+2$. A prime $q\in(m^2,(m+1)^2)$ therefore satisfies $p<q<S(c)$. Legendre’s conjecture supplies this prime for every $m$. For $p<K^2$ the integer $m$ is at most $K$. Here $m\ge2$ because $p\ge2$. Sorenson and Webster verified Oppermann’s stronger prime-in-interval assertion for every $2\le m\le7.05\cdot10^{13}$, with unconditional primality checks. Their work thus supplies the required prime throughout the stated range. Finally $N=p^k c>p^2$, so $N\le K^4$ implies $p<K^2$. [J. Sorenson and J. Webster, *Research in Number Theory* **11**, 4 (2025), introduction, p. 1](https://doi.org/10.1007/s40993-024-00589-4)
