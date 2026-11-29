# Finite covering sets for Sycamore's prime sandwiches

Let $R_k=(10^k-1)/9$. For a positive integer $p$ of decimal length $d$, write $W_k(p)=R_k10^{d+k}+p10^k+R_k$. Sycamore records that every positive wrapping of 37 is divisible by 3, 13 or 37. He also records that every wrapping of 11 is divisible by 11. [OEIS A306861](https://oeis.org/A306861)

Chai Wah Wu studied this same symmetric wrapping in 2015, including arbitrary repeated digits. His Theorem 6 covers every even-width multiple of 11. In §2 he uses factors of a repunit and residue classes of the wrapping length to certify compositeness for a fixed center. We use that periodicity below. Our question asks how many different prime centers a single auxiliary list can cover, allowing each center to contribute itself as an additional divisor. [Wu, §2 and Theorem 6](https://arxiv.org/pdf/1503.08883)

Fix a finite set $S$ of auxiliary primes. Then **only finitely many prime centers $p$ have the property that every positive wrapping has a divisor in $S\cup\{p\}$**. For $S=\{3,13\}$, the complete list is **11 and 37**. The first result allows the extra prime divisor to vary with the center.

**Two wrapping lengths.** If a prime $p$ divides both $W_L(p)$ and $W_{2L}(p)$, then $p$ divides $10^{2L}-1$. To see this, put $X=10^L$, $R=R_L$ and $D=10^d$. We have $R_{2L}=(X+1)R$. Modulo $p$ the two wrappings are $R(DX+1)$ and $(X+1)R(DX^2+1)$. Multiplying the first by $X(X+1)$ and subtracting the second gives $(X^2-1)R$. If $p$ divides $R$ then $X=9R+1\equiv 1$; otherwise $p$ divides $X^2-1$ directly.

**Forcing the two center divisors.** Choose a positive $L$ so that $q\mid R_L$ for each $q\in S$ coprime to ten. For example take a common multiple of all $\varphi(9q)$ for those $q$, using $L=1$ if this set is empty. Euler's theorem gives $9q\mid10^L-1$. Then $q\mid R_{2L}$ as well. Whenever $q\mid R_k$, the identity
$$
W_k(p)=p+R_k\bigl(10^{d+k}+9p+1\bigr)
$$
shows that $W_k(p)\equiv p\pmod q$. Thus if $p\notin S$, these auxiliary primes divide neither $W_L(p)$ nor $W_{2L}(p)$. The remaining possible auxiliary primes 2 and 5 divide no positive wrapping, whose last digit is 1. The covering condition forces both wrappings to be divisible by $p$. It follows that every center lies in $S$ or divides the fixed positive integer $10^{2L}-1$.

**The example's exact scope.** For $S=\{3,13\}$ use $L=6$, since $R_6=111111$ is divisible by both auxiliary primes. The candidate primes from the argument are precisely the prime factors of
$$
10^{12}-1=3^3\cdot7\cdot11\cdot13\cdot37\cdot101\cdot9901,
$$
including both members of $S$. The following wrapping lengths eliminate every candidate except 11 and 37. The last column gives the remainders modulo 3, 13 and $p$, respectively.

| Center $p$ | Length $k$ | Three remainders |
|---:|---:|---|
| 3 | 1 | 2, 1, 2 |
| 7 | 3 | 1, 8, 2 |
| 13 | 2 | 2, 5, 5 |
| 101 | 6 | 2, 10, 20 |
| 9901 | 3 | 1, 4, 8902 |

For 37 the original cover uses 3 when $k\equiv1\pmod3$, 13 when $k\equiv2\pmod3$, and 37 when $3\mid k$. For 11 its own divisor suffices for every $k$. One can also certify both inclusions by testing $0\le k<6$: for every $q\mid R_6$ the pair $(10^k,R_k)$ repeats modulo $q$ after six steps. All of 3, 11, 13 and 37 divide $R_6$.

This obstruction concerns proofs that use a uniform finite list of auxiliary prime divisors. It leaves open the possibility of infinitely many permanently composite centers with new auxiliary primes, or with a different proof of compositeness. The published constructions in which a run of digits is placed inside two copies of the same integer use a different wrapping operation. [Covering constructions in *Integers*](https://math.colgate.edu/~integers/p10erdos/p10erdos.pdf)
