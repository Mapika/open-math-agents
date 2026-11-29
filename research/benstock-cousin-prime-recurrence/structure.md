# Fundamental records and bounded differences in Benstock's recurrence

Let $a(1)=14$, and for $n\ge2$ write $d_n=a(n)-a(n-1)=\gcd(n+c_n,a(n-1))$, where $c_n=5$ at even $n$ and $c_n=1$ at odd $n$. Benstock asks whether every strict record of $d_n$ is a prime $p$ with $p+4$ prime, and whether there are infinitely many records. The following are unconditional structural facts about this specific recurrence. [A213536](https://oeis.org/A213536) · [Registered statement](https://github.com/lefttosolve2/open-math-agents/pull/71266).

## A sufficient test for a cousin-prime record

Put $x_n=a(n-1)-n-5$ and $h_n=x_n-n-5$. All the increments and all the $x_n$ are odd. Indeed $x_2=7$, and the recurrence becomes
$$
d_n=\begin{cases}\gcd(n+5,x_n),&n\text{ even},\\
\gcd(n+1,x_n+4),&n\text{ odd},\end{cases}
\qquad x_{n+1}=x_n+d_n-1.
$$
An odd $x_n$ makes the gcd odd in both branches. One has $h_2=0$ and $h_{n+1}=h_n+d_n-2$. Hence $h_n\ge0$: it decreases by at most one, and at zero necessarily $n$ is even and $d_n=n+5$. In particular $a(n-1)\ge2n+10$, and **every zero of $h_n$ gives a strict record** since $d_j\le j+5<n+5$ for every earlier $j$.

Let $h_n=0$, set $p=n+5$, and let $L=2\lfloor\sqrt{p+4}\rfloor$. If $n-L\ge2$ and all $d_j=1$ for $n-L\le j<n$, then both $p$ and $p+4$ are prime. Throughout this interval $x_j=x_n=p$. A composite $p$ would have an odd prime factor $q\le\sqrt p$ giving a nonunit jump at the even index $n-2q$, since $n-2q+5=p-2q$. A composite $p+4$ would have an odd prime factor $q\le\sqrt{p+4}$. Choose the unique odd $t$ in $[1,2q-1]$ with $t\equiv-8\pmod q$. The odd index $n-t$ then gives a nonunit jump since $n-t+1=p+4-8-t$. Both possibilities contradict the hypothesis. This test applies to one fundamental index and leaves open whether every record has this form or whether all fundamental indices have a sufficiently long preceding run.

For comparison, Rowland proved his prime-difference theorem for the single shift $\gcd(n,a(n-1))$. Shevelev studied the seed $2$, the two arguments $n,n-2$, and twin primes. His Theorem 1 uses a hypothesis bounding the final minor increment before a fundamental point. His separate Conjecture 2 asks whether only main jumps set records. [Rowland (2008)](https://cs.uwaterloo.ca/journals/JIS/VOL11/Rowland/rowland21.html) · [Shevelev, Theorem 1 and Conjecture 2](https://arxiv.org/pdf/0911.5478).

## Infinitely many minor jumps

Call an increment *minor* if $d_n>1$ and $h_n\ne0$. There are infinitely many minor jumps, whether or not record increments are unbounded.

Suppose to the contrary that all sufficiently late nonunit jumps have $h_n=0$. Start beyond this threshold. Until the next zero every step decreases the lag by exactly one, so a zero must occur. At such an index $n$ put $p=n+5$. The jump is $p$, so $x_{n+1}=2p-1$, and $h_{n+1}=p-2$. The subsequent $p-2$ increments are all one, and the next zero has label $p'=2p-1$. Repeating gives arbitrarily large labels $p_j=1+2^j(p_0-1)$. Each sufficiently late label has at least ten preceding unit steps; throughout them the offset $x$ equals $p_j$. Among ten consecutive indices there is an even $i$ with $5\mid i+5$ and an odd $i'$ with $5\mid i'+1$. Hence $5\nmid p_j$ and $5\nmid p_j+4$. If $p_0\equiv1\pmod5$, the second exclusion fails identically. Otherwise the order of 2 modulo 5 is four, so among any four consecutive labels one has $p_j\equiv0\pmod5$. This contradiction proves the assertion. The same reasoning shows that four successive complete stretches between fundamental indices cannot all be free of minor jumps if the first label is at least 13.

## A criterion for finitely many records

The following conditions are equivalent.

1. There are only finitely many strict records.
2. The sequence of increments is bounded.
3. The increments are eventually periodic.

The first equivalence holds for any sequence of positive integers. For $d_n\le B$ choose $L=\operatorname{lcm}(2,1,\ldots,B)$. Since $d_n\mid L$, the true increment equals $\gcd(n+c_n,a(n-1),L)$. Both this value and the state at the next step are determined by $(n\bmod L,a(n-1)\bmod L)$. A finite deterministic orbit is eventually periodic. The reverse implication is immediate. The same proof works from an eventual bound. On a cycle of length $T$ put $D=\sum d_j$ over one period. Then $a(n+T)=a(n)+D$ on the tail and $D/T\ge2$ by the invariant above. In particular, any proof of aperiodicity of the increments, or that no prospective cycle can have mean at least two, would give infinitely many records.

A candidate affine tail has a finite exact verification. Take an even period $T$, a starting index $n_0\ge2$, and claimed positive increments $d_j$ for $0\le j<T$. Compute the actual starting value $A=a(n_0-1)$, put $D=\sum_j d_j$, and for each phase put $u=n_0+j+c_{n_0+j}$, $v=A+\sum_{i<j}d_i$. The test requires $d=d_j$ to divide $u,v,T,D$; these divisibilities are necessary if the pattern holds forever. After dividing all four entries by $d$, write them as $U,V,S,R$. One needs $\gcd(U+St,V+Rt)=1$ for every nonnegative integer $t$. If $\Delta=UR-VS=0$, the inputs lie on a fixed rational ray and their gcd grows unboundedly because $S,R>0$. If $\Delta\ne0$, check for each prime $q\mid |\Delta|$ that the two linear congruences $U+St=V+Rt=0\pmod q$ have no common solution. This is necessary and sufficient: every common prime divides $\Delta$, and any solution class contains a nonnegative integer. Induction over the phases and successive periods now gives the exact original recurrence forever. Thus a false infinitude claim would admit a finite arithmetic certificate; no such tail is known here.
