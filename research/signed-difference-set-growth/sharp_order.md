# The order of growth of Tian’s signed difference sets

Let $A(n)$ be the number of distinct signed difference sets of permutations on $n$ letters, in [Baohua Tian’s A343419](https://oeis.org/A343419). We prove
$$
A(n)=\Theta(2^{n/2}).
$$
The conjecture $A(n)\le 2A(n-1)$ for every $n$ remains open.

Set $m=n-1$ and write $P_i$ for the position of value $i$, with $0\le i\le m$. A spacing $d\in[1,m]$ is **pure** when all differences $P_{i+d}-P_i$ have the same sign. Record that sign at its **defect** $h=m-d$ and leave the other defects unmarked. This signed support determines the original difference set and conversely. We use two previous facts, with their proofs linked below.

* The pure spacings, together with zero and all integers greater than $m$, form a numerical semigroup of conductor at most $m$. Every such semigroup occurs, since all its pure spacings can be given positive sign by a permutation. In particular $m$ is pure. The construction choosing an arbitrary subset of the integers strictly between $m/2$ and $m$ gives $A(n)\ge 2^{1+\lfloor(n-2)/2\rfloor}$ for $n\ge2$. [Support characterization and construction](proof.md)
* Three defects $a<b<c$ with alternating signs satisfy $c>a+b+\gcd(b-a,c-b)$. Hence on any interval $[s,2s)$ for integer $s\ge1$, the sequence of signs at marked sites has at most one change. If there are $k$ sites marked, this gives at most $2(k+1)$ signings. Partitioning $[1,t]$ into dyadic intervals and allowing two choices at zero gives a bound $D(t)=\exp(C\log^2(t+2))$ for the number of possible signings of a fixed set of marked sites in $[0,t]$, for an absolute $C$. This bound also applies on any subinterval by the same partition. It holds uniformly in the choice of marks and signs outside that subinterval. [Three-defect proof](thresholds.md)

## A switch forces an arithmetic progression

Put $L_i=P_i$ and $R_j=P_{m-j}$. A positive defect $h$ means $L_i<R_j$ for every pair of nonnegative indices with $i+j=h$. Suppose $a$ is positive and $b=a+\delta$ is negative. For $0\le i\le a$,
$$
L_i<R_{a-i}<L_{i+\delta}.
$$
If $h\le a$ is positive and $h\ge\delta$, then for every $i+j=h-\delta$ we have $L_i<L_{i+\delta}<R_j$. Thus $h-\delta$ is positive. Induction forces all the nonnegative defects $a,a-\delta,a-2\delta,\dots$ to have the sign at $a$. Reversing the permutation proves the assertion with the signs exchanged.

## Average signing count on an interval of free sites

For integers $0\le u\le t<m$, choose the marks on $(u,t]$ independently with probability $1/2$. For each resulting subset take the number of its distinct signings that can occur in a permutation, allowing any behavior outside the interval. We claim its expectation is at most
$$
E(u)=\exp(C'\log^2(u+2))
$$
for an absolute $C'$, uniformly in $m,t$. Additional restrictions on the exterior can only decrease this upper bound.

The signings having no change contribute at most two. For any other signing, take its last switch between consecutive marked sites $a<b$ in the interval and put $\delta=b-a$. For each fixed choice of $a,b$, at most $2D(a)$ signings can occur for any given subset: restrict a signing to $(u,a]$ and choose the common sign of all marks at and beyond $b$. The $\delta-1$ sites strictly between $a$ and $b$ must be empty. The switch forces at least $(a-u)/\delta$ distinct marked sites in $(u,a]$, by the arithmetic progression above. These two sets are disjoint, so the probability of the necessary event is at most
$$
2^{-(\delta-1)-(a-u)/\delta}.
$$
Now $\delta+(a-u)/\delta\ge\delta/2+\sqrt{2(a-u)}$. Sum first over $\delta\ge1$. Up to an absolute factor the remaining sum is $\sum_{a>u}D(a)2^{-\sqrt{2(a-u)}}$. Terms with $a\le2u$ contribute at most $uD(2u)$; for $a>2u$ the sum is bounded by the convergent series $\sum_{a\ge1} D(a)2^{-\sqrt a}$. Increasing $C'$ proves the assertion.

## Semigroup estimates

Let $s$ denote the least positive member (multiplicity) of a semigroup and $F$ its largest missing integer. The semigroup of all nonnegative integers can be counted separately. The depth is $q=\lceil(F+1)/s\rceil$. We need the following two consequences of [Sean Li, *Counting numerical semigroups by Frobenius number, multiplicity, and depth*](https://escholarship.org/uc/item/38w3q7f8).

1. For fixed $m,s$ with $2s\le m$, the number of semigroups with $F<m$, multiplicity $s$, and depth at most three is at most
   $$
   C_0\,2^{m/2}\rho^{m-2s}
   $$
   with absolute $\rho<1$. At depth at most two the conductor is at most $2s$, leaving at most $2^s$ choices. At depth three $F=2s+j$, where $1\le j\le s-1$ and $j<m-2s$. Li’s Proposition 2.10(ii), with word length $s-1$, gives exactly $2^{s-1-j}K_j$ choices, where $K_j$ is the number of stressed 3-Kunz words of length $j$. The remark following that proposition deduces $K_j=6^{j/2+o(j)}$ from Theorem 1.3. Choose $\sqrt6<\lambda<\sqrt8$ and bound $K_j\le C\lambda^j$ for every $j$. With $p=m-2s$, the geometric sum is $O(2^s(\lambda/2)^p)=O(2^{m/2}(\lambda/\sqrt8)^p)$, as claimed.
2. The total number of semigroups with $F<m$ and $q\ge4$ is $O(b^m)$ for some $1<b<\sqrt2$. To spell out the exponential gap in the proof of Li’s Corollary 4.2, for each fixed $4\le q\le100$, Corollary 1.4 gives $c_{q-1}^{F/(q-1)+o(F)}$, with $c_{q-1}=\sqrt{\lfloor(q+1)^2/4\rfloor}$. Its exponential base is at most $((q+1)/2)^{1/(q-1)}\le(5/2)^{1/3}<1.4$. The monotonicity follows from that of $\log(1+x)/x$ for $x>0$. For $q>100$, Corollary 2.9 gives at most $Fq^{F/(q-1)}$ for each depth. Since $q^{1/(q-1)}$ decreases in $q$, and at most $F+1$ depths occur, their total is at most $F(F+1)101^{F/100}$. Thus the sum at each $F$ is $O(1.4^F)$, uniformly in $F$. Sum over $F<m$.

## Count by the smallest pure spacing

For $m\ge1$ every support has a least pure spacing $s\in[1,m]$. For $s\ge m/2$ all spacings strictly between $s$ and $m$ can be chosen freely. Once they are chosen, every sum of two positive members that is at most $m$ equals $m$. The free defects are the integers strictly between $0$ and $m-s$. Only the two endpoints can contribute additional signs. Thus the interval estimate with $u=0$ bounds the number of signed profiles by $4\max(1,E(0))2^{m-s}$ for each $s$, including the cases of an empty interval or coincident endpoints. Summing gives $O(2^{m/2})$.

Suppose next that $m/3<s<m/2$ and set $p=m-2s$, so $0<p<s$. There are three intervals of potential marks:
$$
[0,p],\qquad (p,s),\qquad [s,s+p].
$$
No larger defect is possible since $m-s=s+p$. For each fixed choice of exterior support in the two closed intervals that occurs at all, every assignment of middle bits is allowed. Indeed, the corresponding spacings satisfy $m-s<d<2s$: they cannot be sums of two positive members (each is at least $s$), and $d+s>m$ precludes their use in any sum constraint inside $[1,m]$. They also exceed $s$. Thus the conditional uniform distribution on supports is exactly that of fair independent bits there.

The number of signings on $[0,p]$ is at most $D(p)$. On the last interval it is at most $2(p+2)$ since $s+p<2s$. The interval estimate bounds the mean signing count on the middle by $E(p)$, including the empty case. Multiplying these bounds is valid pointwise for the two exterior factors. The mean number of signings is therefore at most $\exp(O(\log^2(p+2)))$ on every such family. All these semigroups have depth at most three since $F<m<3s$. Semigroup estimate 1 bounds the contribution summed over all such $s$ by
$$
O(2^{m/2})\sum_{p\ge1}\rho^p\exp(O(\log^2(p+2)))=O(2^{m/2}).
$$

For $s\le m/3$ we allow all $D(m)$ signings per support. For depth at most three, $p=m-2s\ge m/3$, so estimate 1 makes the total at most $O(mD(m)2^{m/2}\rho^{m/3})=o(2^{m/2})$. The semigroup with no missing integer contributes at most $D(m)$. At depth four or greater, estimate 2 gives $O(D(m)1.4^m)=o(2^{m/2})$. This completes the upper bound. The single-orientation construction recalled above supplies the lower bound. Consequently $\log_2 A(n)=n/2+O(1)$.

The asymptotic notation bounds the normalized sequence above and below by positive absolute constants. A limit for either parity and the conjectured adjacent-size inequality require further arguments.
