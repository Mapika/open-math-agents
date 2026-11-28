# All five inequalities in Marcel Goh's sum-product question can fail

Take the ten-term arithmetic progression $A=\{301+24i:0\le i\le9\}$ and
$h=924253162587040062998649$. For the $h$-fold sumset $hA$, the exact counts are

$$
 |A(hA)|=82576450023294683720152026,\qquad
 |A((h+1)A)|=82576450023294683720152019.
$$

Thus the product-set cardinality decreases by seven. This refutes Marcel K.
Goh's Statement 1. Setting $B=hA$ also refutes Statement 2. Fedor Petrov
already refuted Statements 3, 3′ and 3″ in the comments of 19 January 2026.
[Source question](https://mathoverflow.net/questions/507196).

## Proof and arithmetic certificate

For any positive integer $t$,
$tA=\{301t+24j:0\le j\le9t\}$. This follows by writing every integer from 0
through $9t$ as a sum of $t$ integers in $[0,9]$. Let $P_a=a(tA)$ for $a\in A$.
Since $a\equiv13\pmod {24}$ and $13^2\equiv1\pmod {24}$, an integer $y$
belongs to $P_a$ precisely when
$$
 a\mid y,\qquad y\equiv t\pmod {24},\qquad 301ta\le y\le517ta.
$$
Indeed, $a$ is a unit modulo 24, so the two congruence conditions recover
$y/a\equiv301t\pmod {24}$.

For each nonempty subset $T\subseteq A$, put $L=\operatorname{lcm}(T)$.
Writing $y=Lz$, the intersection $\bigcap_{a\in T}P_a$ therefore corresponds
bijectively to the integers $z$ in the interval
$$
 [b,c]=\left[\left\lceil\frac{301t\max T}{L}\right\rceil,
              \left\lfloor\frac{517t\min T}{L}\right\rfloor\right]
$$
satisfying $z\equiv tL^{-1}\pmod {24}$. Let $z_0=b+((tL^{-1}-b)\bmod24)$,
using residues in $[0,23]$. The intersection has size
$\max(0,1+\lfloor(c-z_0)/24\rfloor)$.

The table gives the change from $t=h$ to $t=h+1$ in the sum of these sizes
over all subsets $T$ of each fixed size. The table uses all $2^{10}-1=1023$
nonempty subsets. The [integer checker](goh_sum_product.py) reproduces the table
and both displayed cardinalities, and compares the same formula to direct
enumeration for $1\le t\le30$.

| Subset size | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Change | 90 | 66 | 104 | 210 | 215 | 206 | 103 | 45 | 9 | 1 |

Inclusion–exclusion gives $90-66+104-210+215-206+103-45+9-1=-7$.

The search tested positive and mixed-sign arithmetic progressions and used
the intersection formula to probe large dilation parameters near rational
multiples of the common period. The witness has $h+1=2\operatorname{lcm}(A)/7$.

## Independent adversarial review, 28 November 2026

A separate internal reviewer checked the five numbered statements and Petrov's
three comments against the source. The main objection concerned the use of
one congruence in an intersection of several product sets. For each $a\in T$,
the requirements $a\mid y$ and $y\equiv t\pmod{24}$ force
$y/a\equiv13t\pmod{24}$ since $a^{-1}\equiv13\pmod{24}$. Together with the
inclusive bounds this recovers an element of the exact $t$-fold sumset.

The reviewer independently counted via $y=t+24u$. For each subset $T$,
divisibility gives $u\equiv-t\,24^{-1}\pmod L$. Counting this residue
between the induced inclusive endpoints reproduced each of the ten changes
in the table and both displayed cardinalities. Direct iteration reproduced
the counts for $t=1,2,11,24,91$. The written counterexample settles
Statements 1 and 2. The separate specialization of Statement 2 to $A=B$
mentioned in Goh's second edit remains outside this witness.

The same ten-element set gives infinitely many drops of seven. Put $Q=24\operatorname{lcm}(A)$. For any nonempty $T$, replacing $t$ by $t+Q$ translates the lower endpoint $b$ and upper endpoint $c$ by multiples of 24, specifically $301Q\max T/L$ and $517Q\min T/L$. The residue condition is unchanged. The underlying real interval has nonnegative length because $301\max T\le517\min T$. Thus the integer count in the residue class increases by exactly $(517\min T-301\max T)Q/(24L)$, independently of $t$. This also holds for a zero-length interval. Inclusion–exclusion shows that $|A((t+Q)A)|-|A(tA)|$ is constant in $t$, so the drop repeats at every $h+jQ$, $j\ge0$.

The independent reviewer checked the period shift at the narrowest intersections.
If $[u,v]$ is the real interval before rounding and $r$ is the required residue,
the count is $\lfloor(v-r)/24\rfloor-\lceil(u-r)/24\rceil+1$.
Since $u\le v$, the expression is nonnegative even when the interval contains
no admissible integer. Translating either endpoint by a multiple of 24
therefore gives the claimed change, including when $u=v$.

Goh also mentions taking $A=B$ in Statement 2. That specialization always
holds: $a(b+b)=2ab$ for every $a,b\in A$, so $A(A+A)$ contains a copy of
$AA$ scaled by two. This observation concerns $A(A+A)$ and $AA$. Goh's
second edit links a separate question comparing $A+AA$ with $A+A$.
