# A shortest superstring for consecutive binary integers

Let $a(n)$ be the minimum length of a binary word containing the ordinary binary representations of every integer from $1$ through $n$ as contiguous substrings. Then
$$
\limsup_{n\to\infty} \frac{a(n)}n=2.
$$
This proves Liangzhou Chen's August 2026 conjecture. Chen tabulated the first 32,768 terms. Thomas Scheuerle previously noted a connection between lexicographically largest superstrings and de Bruijn cycles. [Original sequence A175808](https://oeis.org/A175808) · [Registered statement](https://github.com/lefttosolve2/open-math-agents/pull/55146)

For the upper bound, choose $k$ so that $2^{k-1}\le n<2^k$. A binary de Bruijn cycle of order $k$ contains each length-$k$ word cyclically. Appending the first $k-1$ symbols gives a linear word of length $2^k+k-1$ containing all such words. Every shorter binary representation extends on the right to a length-$k$ word, so $a(n)\le2^k+k-1\le2n+k-1$. Since $k/n\to0$, the upper limit is at most two. [N. G. de Bruijn, *A combinatorial problem* (1946)](https://pure.tue.nl/ws/portalfiles/portal/4442708/597473.pdf)

For the lower bound fix positive integers $r,m$, let $q=2^r$, and group $rm$ bits into $m$ successive blocks of $r$ bits. Mark the block $M=10\ldots0$. All words whose first block is $M$ are binary expansions of positive integers at most
$$
N = \frac{q^m}{2}+q^{m-1}-1.
$$
Fix any superstring $W$ for $1,\ldots,N$. For each sequence $v$ of $m-1$ blocks choose one starting position $s(v)$ of the word $Mv$ in $W$. Number positions starting at zero.

Consider any word $x$ of $m$ blocks containing $M$. Let $j$ be the number of blocks preceding its first $M$ and let $v$ be the word obtained by deleting this first $M$. Its first $j$ blocks all differ from $M$. Associate to $x$ the bit position $s(v)+rj$ in $W$. This position lies within the chosen occurrence even for $j=m-1$.

This association is injective. If two charged positions coincide and one chosen start is later than the other, their difference is $r d$ for an integer $d$ between $1$ and the earlier word's $j$. The block at the later start is $M$. At that same position, the earlier occurrence has the $d$-th block of its tail, which differs from $M$. Thus the starts agree. Their $rm$ bits determine the same tail, the charged position determines the same $j$, and reinserting $M$ recovers the same $x$. This argument allows overlapping occurrences and arbitrary binary offsets for their starts.

There are $q^m-(q-1)^m$ block words containing $M$. It follows that
$$
a\!\left(\frac{q^m}{2}+q^{m-1}-1\right)\ \ge\ q^m-(q-1)^m .
$$
For fixed $r$, the inputs tend to infinity with $m$, and division by $N$ gives a limiting lower bound of $1/(1/2+1/q)$ because $(1-1/q)^m\to0$. Taking arbitrarily large $r$ proves the matching lower limit on the limsup.
