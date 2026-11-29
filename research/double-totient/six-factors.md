# An all-size exclusion for the odd three-factor case of A110074

The only positive integer with at most six distinct prime factors satisfying
$$6\varphi(v)=5v-1$$
is $v=5$. In particular any further solution to Firoozbakht’s equation of the form $n=9q$, with $q$ prime, would require at least seven distinct prime divisors of $v=(q-1)/8$. This conclusion holds with no bound on $n$. At $v=5$ we get $q=41$ and $n=369$. The reduction to the auxiliary equation and the separate magnitude-bounded search using the published Carmichael census are given in the [three-factor study](carmichael24.md). [Original problem](https://oeis.org/A110074)

The equation implies $\gcd(6\varphi(v),5v)=1$. Thus $v$ is squarefree and coprime to six. The value $v=1$ fails. A prime solution must satisfy $6(v-1)=5v-1$, giving $v=5$.

For a fixed number $k$ of distinct primes, take the factors in increasing order. Write $u$ for a product of the factors already chosen, $b=6\varphi(u)$ and $a=b-5u$. A viable prefix satisfies $\gcd(b,5u)=1$. If a suffix $w>1$ of $r$ primes remains, then
$$
a w=b(w-\varphi(w))-1>0.
$$
If $p$ is the least suffix prime, the elementary product inequality gives
$$
\frac ab=1-\frac{\varphi(w)}w-\frac1{bw}
  <\sum_{q\mid w,\ q\ {
m prime}}\frac1q\le\frac rp .
$$
Consequently $p<rb/a$. This bounds each next prime by a finite interval, regardless of the size of the final answer. The lower bound starts at five and moves beyond the last chosen prime.

The terminal factorization below also appears in Deep Bhattacharjee’s treatment of two remaining primes for Lehmer’s totient problem. His algebraic substitution applies here with his $A=5u$ and $MB=b$. The six-factor exclusion here comes from running the search for the specific equation $6\varphi(v)=5v-1$. [Bhattacharjee, two-prime completion](https://github.com/anaxia-research/eLhmr/blob/main/paper/final_prime_appendix.tex)

With two primes $s<t$ left, the equation becomes $ast-b(s+t)+(b+1)=0$. Therefore
$$
(as-b)(at-b)=D,\qquad D=b^2-a(b+1).
$$
The first factor is positive because $(as-b)t=b(s-1)-1>0$. The checker enumerates precisely the relevant positive divisors $j$ of $D$ with $j<D/j$, testing whether $s=(j+b)/a$ and $t=(D/j+b)/a$ are integers and $s$ exceeds the previous prime. Before factoring, an empty range can be discarded since $b/a<s\le(b+\lfloor\sqrt D\rfloor)/a$.

| Number of primes in $v$ | Terminal prefixes after range checks | Integral candidate pairs | Pairs with both endpoints prime |
|---|---:|---:|---:|
| 2 | 1 | 1 | 0 |
| 3 | 2 | 1 | 0 |
| 4 | 18 | 1 | 0 |
| 5 | 400 | 5 | 0 |
| 6 | 272,578 | 7 | 0 |

Run the [certificate](six-factors.py) with Python 3.10 or later and GNU coreutils, for example `python3 six-factors.py 4`. GNU factor supplies candidate factorizations. The script checks each product and certifies every reported prime divisor used to enumerate divisors. For a large reported prime $P$, it factors $P-1$ recursively. For each prime $q\mid P-1$ it verifies a witness $w$ with $w^{P-1}=1\pmod P$ and $\gcd(w^{(P-1)/q}-1,P)=1$. For any prime divisor $l$ of $P$, this forces the full $q$-power of $P-1$ to divide $l-1$. Hence $P-1\mid l-1$, so $l=P$. At each integral candidate pair a nontrivial factorization of one endpoint certifies its rejection. The complete console output is in [results.log](results.log).
