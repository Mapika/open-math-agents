# The eventual maximum for cyclic arithmetic-progression arrangements

Let $a(n)$ be the largest possible number of distinct labels from $1,\ldots,n$ arranged on a circle so that every three consecutive labels form an arithmetic progression in some order. Fausto A. C. Cariboni introduced this problem. Colin Barker conjectured a rational generating function and a recurrence beginning at $n=16$. [OEIS A334625](https://oeis.org/A334625)

**Theorem.** For every $n\ge235$,
$$a(n)=3\lfloor n/3\rfloor.$$
The same equality holds for every $n\ge9$ outside the multiples of six. In particular a full cycle exists on every $240+6j$ labels for $j\ge0$.

The starting cycle on 240 labels was found and certified by DavidAGRG. It already contradicts the generating function's prediction $a(240)=237$. The extension below turns that finite witness into the corrected eventual formula. Cariboni supplied the smaller seeds used here and the modulo-three observation for full cycles. [Prior 240-label disproof](https://github.com/lefttosolve2/open-math-agents/pull/77690) · [Cariboni's examples](https://oeis.org/A334625/a334625.txt) · [Related full-cycle entry](https://oeis.org/A336351)

### Extending a cycle by six labels

Suppose the cyclic order is
$$1,5, P,4,2,3,$$
where $P$ is the intervening list. Write $c=(1,5,P,4,2)$, with the closing label 3 removed. Translate $c$ by six, preserving its order. The new cyclic order is
$$1,5,9,\quad c+6,\quad 6,4,2,3.$$
If the original labels are all of $[1,m]$, the translated block contains $[7,m+6]$ except 9. The seven explicitly written positions supply $1,2,3,4,5,6,9$. More generally, every missing original label moves up by six. The pattern at both ends is preserved.

Inside the translated block, every triple is valid. At the first join the consecutive labels are $1,5,9,7,11$, whose three triples have common differences $4,2,2$ after sorting. At the other join the translated tail $10,8$ meets $6,4,2,3,1,5$. Its triples, including those around the end of the cycle, have common differences $2,2,2,1,1,2$ after sorting. This proves that the operation can be repeated indefinitely.

Three rotated seeds suffice. Cariboni's full nine-cycle is $1,5,9,7,8,6,4,2,3$. His twelve-cycle $1,5,9,13,11,12,10,8,6,4,2,3$ omits only 7 from $[1,13]$. DavidAGRG's displayed full 240-cycle starts $1,5$ and ends $4,2,3$. We obtain full cycles on $9+6j$ and $240+6j$ labels, and cycles of size $12+6j$ in $[1,13+6j]$. Allowing extra unused labels preserves each construction.

### Upper bound

Every admissible cycle has length divisible by three. To see this even for a proper subset, subtract the smallest label, then divide all labels by the greatest common divisor of the differences from the smallest. They remain distinct integers with the same arithmetic-progression property, and cannot all have the same residue modulo three. The sum of any three consecutive labels is zero modulo three, since it is three times the middle value of that progression after sorting. Subtract two consecutive such identities. Labels three positions apart have equal residue. If the cycle length were coprime to three, stepping by three would visit every position, forcing them all to have the same residue. This contradiction gives $a(n)\le3\lfloor n/3\rfloor$.

For $n\equiv3,4,5\pmod6$ and $n\ge9$, use the largest $9+6j\le n$. For $n\equiv1,2\pmod6$ and $n\ge9$, use the largest $13+6j\le n$ and the corresponding cycle of size $12+6j$. Finally, for $n\equiv0\pmod6$ with $n\ge240$, use the full even seed family. These cases establish the formula. This proof does not require a computation ruling out cycles on the smaller multiples of six.

### Why each of Barker's two conjectures fails

The generating-function denominator factors as $(1-x)(1-x^6)$. Its inverse has coefficient $1+\lfloor j/6\rfloor$ in degree $j$. Multiplication by the proposed numerator gives $3(40+39+38-38)=237$ in degree 240. The actual value is 240.

The recurrence would make $a(n)-a(n-6)$ constant for $n\ge15$. At $n=15$ that difference is $15-9=6$. Applying it backward from $a(240)=240$ forces $a(12)=12$. The finite obstruction at twelve is small enough to verify directly. Start with every one-label path and repeatedly append any unused label of $[1,12]$ that preserves the last triple condition; any allowable linear order is generated this way. Of the 18 full-length linear paths, none satisfies both closing triples. The Lean file proves that the search covers every admissible list and checks the closing tests in the kernel. This also gives $a(12)=9$, using the nine-cycle and divisibility.
