# The binary-prefix greedy sequence is a permutation

Start with 2. At each subsequent step choose the least unused positive integer whose binary representation is a prefix of the new partial sum. Rémy Sigrist's [A316993](https://oeis.org/A316993) asks whether the sequence continues forever and takes every positive integer. Both assertions hold.

Write an event as a pair $(S,x)$, where $S$ is the sum immediately before choosing $x$. For $A_k=2^k-1$, a positive integer $x$ qualifies for the prefix test precisely when
$$
 S=A_kx+d,\qquad 0\le d\le A_k
$$
for some $k\ge1$. In fact the new sum is $2^kx+d$, appending exactly $k$ binary digits, including leading zeros in the suffix. Since $S>0$, the suffix is nonempty, and its length is uniquely determined by the difference of the two binary lengths. Call it the depth of the event. For every fixed $r\ge1$, the integer $y=\lfloor S/A_r\rfloor$ qualifies whenever it is positive.

The second term is 1. From then on the sum is larger than every used term, and $x=S$ is an unused candidate, since doubling appends a zero. Thus the sequence continues, the terms are distinct, the sums increase to infinity, and each bounded set of term values occurs only finitely often.

**Lemma.** The depths tend to infinity.

Suppose otherwise and let $j$ be the least depth occurring infinitely often. Discard finitely many early events so subsequent depths are at least $j$. Choose infinitely many root events of depth $j$, and use the preceding sums $T\to\infty$ of these events as scales. Say a family of events has location $z>0$ on this sequence of scales if its preceding sums divided by $T$ tend to $z$. We may pass to infinite subsequences whenever necessary. The roots have location 1.

Consider a family of depth $k$ and location $z$, and fix $r>k$. In an event $(S,x)$ of this family, $x/T\to z/A_k$, whereas $y=\lfloor S/A_r\rfloor$ has $y/T\to z/A_r$. Eventually $0<y<x$, so the greedy rule implies that $y$ was used previously. Its occurrence is eventually past every fixed initial segment. Write $S'$ for its preceding sum and $l$ for its depth. We have $S'+y\le S$. If $l\ge r$, then $S'+y\ge(A_r+1)y$, whereas $S<A_ry+A_r$, impossible for $y\ge A_r$. Thus $j\le l<r$. After extraction the depth $l$ is constant and $S'=A_ly+O(A_l)$. We have obtained an earlier family with depth $l$ and location $zA_l/A_r$.

A second observation is that a family at location $u$ of depth $k$ excludes any family on the same scales at location strictly between $u$ and $u(1+1/A_k)$. Indeed, the starts of distinct events cannot fall strictly between an event's start and its end. At two strictly ordered limiting locations, the starts are eventually strictly ordered in the same way.

Put $a=A_j$, $b=A_{j+1}=2a+1$ and $c=A_{j+2}=2b+1$. From the root, choosing $r=j+1$ forces a predecessor of depth $j$ at location $a/b$. Repeating this once forces a depth-$j$ predecessor at location $(a/b)^2$. From the root choose $r=j+2$ instead. Its predecessor has depth $j+1$ or $j$, and is therefore at $b/c$ or $a/c$, respectively. All three extractions are finite and may be made successively on the same root subsequence.

The two identities $b^2-ac=a+1>0$ and $(a+1)c-b^2=3a+2>0$ give
$$
\frac ab < \frac bc < \frac{a+1}{b}
=\frac ab\left(1+\frac1a\right).
$$
The location $b/c$ is therefore strictly inside the excluded interval following $a/b$. Multiplying the same strict inequalities by $a/b$ puts $a/c$ strictly inside the excluded interval following $(a/b)^2$. Both alternatives are impossible. This proves the lemma.

For every event $x/S\le1/A_k$. The lemma implies $x/S\to0$. Suppose there is a least missing positive integer $h$. After some finite time every positive integer smaller than $h$ has been used. For large $k$, let $S$ be the first partial sum at least $A_kh$, and $P$ its predecessor. The crossing takes place arbitrarily late, so $S-P\le P/h<A_k$. Thus $A_kh\le S<A_kh+A_k$. At the next step $h$ qualifies and is the least unused integer. This forces its occurrence, a contradiction. Together with distinctness this proves the conjecture.
