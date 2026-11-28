# A finite test for Kuca's three-even-term conjecture

Borys Kuca proved that for odd \(n\ge5\) with \(n-1\) a power of two, the first three even terms in the greedy additive sequence \(V(2,n)\) are \(2,2n,2n^2+2\). Its summands may coincide, and pairs are unordered. The conjecture says there are no further even terms. [Kuca, Theorem 3.1 and Lemma 3.9](https://arxiv.org/abs/1804.09594)

**Scope.** The test below gives finite certificates covering the entire infinite sequence at individual values of \(n\). The [full proof](kuca_three_even_proof.md) uses these windows for the two smallest parameters and a different reflection argument for all larger parameters.

Put \(L=n^2+1\) and let \(a_i\) indicate the odd terms \(n+2i\) in a companion sequence in which exactly the three proposed even terms are present. Set \(a_i=0\) for \(i<0\), \(a_0=1\), and for \(i>0\) set
\[
 a_i=[a_{i-1}+a_{i-n}+a_{i-L}=1].
\]
An odd sum uses one odd and one even term, so this rule agrees with the original recurrence up to its first discrepancy. The candidate even integer \(2n+2s\) has one representation for each \(0\le i\le j\) with \(i+j=s\) and \(a_i=a_j=1\), together with the unordered representations by two of the three even terms. Proving at least two representations for every \(s>L-n\) suffices by induction and Kuca's first-three-terms result.

## The finite certificate

Every block of \(L\) consecutive bits starting at a nonnegative position has at least one 1. If the first all-zero block began at \(j>0\), then \(a_{j-1}=1\), and the recurrence at \(j+L-1\) has just this one nonzero predecessor. The block starting at zero contains \(a_0\).

For a finite index interval \(I\), mark the indices where \(a_i=1\). Whenever a set \(\{r,r+1,r+n,r+L\}\subset I\) has three marked positions, mark the fourth. Call the interval successful if this procedure produces \(L\) consecutive marks.

Suppose two disjoint intervals are successful, both contained in \([0,K)\). For any \(s\ge2K\), every unordered representation with one index in these intervals has that index strictly less than its partner. If there were at most one representation, in one of the two intervals every original mark would imply \(a_{s-i}=0\). The recurrence at \(s-r\) excludes having a single 1 among the four reflected bits. Thus the zero implication extends to every mark produced by the procedure. A successful interval would give a block of \(L\) consecutive zeros, contradicting the preceding paragraph. This proves that every \(s\ge2K\) has two odd–odd representations. Alternatively three pairwise disjoint successful intervals suffice for every \(s\ge K\), since a single unordered representation then involves at most two original marks.

The companion checker uses two windows of length \(10L\) in the region starting at \(nD\), where \(D=n^2-n+1\). It verifies the remaining finite interval by counting different unordered witnesses. For \(n=5,9,17,33,65,129,257,513\), two successful windows were found. For the first seven parameters the first two windows succeed. For 513 the second and third succeed. The finite part goes through \(285276282\) for 513. [Verifier](kuca_three_even.cpp)

## Structure before the first two successful windows

Write \(q=n-1=2^k\), and \(i=jD+r\) with \(0\le r<D\). For \(0\le j\le q\), all bits with \(0\le r<n\) are 1, and the bit at \(r=n\) is 0. The remaining positions have a unique expression \(r=hn+1+s\), \(1\le h<q\), \(0\le s\le q\). Their bit is zero at \(s=q\). For \(s<q\), it is
\[
 \binom{h-1}{j}\binom{h+s}{h}\pmod 2.
\]
Here \(\binom{a}{b}=0\) when \(b>a\).

To verify the formula, use induction in \(i\). At a row start \(r=0\) with \(j>0\), the previous position has bit zero. The two longer steps see the \(s=0\) entries in the final rows of the preceding two blocks, counting a negative block as zero. The sum of their bits is odd by Pascal's identity and \(\binom{q-1}{j-1}\equiv1\pmod2\). Exactly one is 1. For \(1\le r<n\) the two final-row entries are both zero, since \(\binom{q-1+s}{q-1}\) is even for \(1\le s<q\), and the special last entry is zero. Thus the initial run propagates. At \(r=n\) the predecessors at distances 1 and \(n\) are both 1. In the first block the same conclusions follow directly from the seed.

For \(h=1,s<q\), the long predecessors are both 1 when \(j>0\), hence the whole row vanishes. For \(j=0\) just one is 1, and the row alternates, beginning with 1. For \(h>1,s<q\) the long predecessors have the common second factor \(\binom{h-1+s}{h-1}\) and the first factors \(\binom{h-2}{j},\binom{h-2}{j-1}\). If both are 1, then \(\binom{h-1}{j}\) is even, so the horizontal predecessor at \(s-1\) is zero (it is also zero before the row). Thus the three predecessors never all equal 1, and the recurrence is addition modulo two. Pascal's identity in the two coordinates gives the formula. At \(s=q\), the horizontal predecessor vanishes because \(q-1\) has all its first \(k\) binary digits set and \(h>0\); the two others vanish at the ends of the previous rows or at \(r=n\). This proves the claimed initial structure. It stops at the block \(j=q+1\), whose initial run actually disappears.
