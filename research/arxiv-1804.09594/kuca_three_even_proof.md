# The even terms of Kuca's additive sequences

Let $V(2,n)$ start with $2,n$. At each step append the least larger integer which has exactly one unordered representation as the sum of two earlier terms, permitting a term to be used twice. For every $n=2^k+1\ge5$, the even terms are exactly $2,2n,2n^2+2$. Borys Kuca proved that these are the first three even terms and asked whether there is a fourth. The proof below treats the full family and every later index. [Kuca's Theorem 3.1 and Conjecture 3.1](https://arxiv.org/abs/1804.09594)

Write $q=n-1$, $L=n^2+1$, $D=L-n$. Consider the companion odd set consisting of $n+2i$ at the marked indices $a_i=1$, where $a_i=0$ for $i<0$, $a_0=1$, and for $i>0$ the bit $a_i$ is one if and only if precisely one of $a_{i-1},a_{i-n},a_{i-L}$ is one. Indeed, the three proposed even terms are $2,2n,2L$, so these are exactly the possible summands paired with an odd term to give $n+2i$. For the even candidate $2n+2s$, an odd–odd representation is exactly an unordered pair of marked indices summing to $s$. It suffices to rule out unique representations for every $s>D$, since Kuca's theorem settles all smaller candidates through the third even term. The first possible discrepancy between the companion and the greedy sequence would have to follow the same rule on the same earlier terms.

For $n\ge17$ we use the binary structure of the recurrence to find two representations throughout an initial interval. Beyond it we reflect about the target sum. A single representation would force a sparse binary word which violates the recurrence. For $n=5,9$ two finite intervals force the conclusion at every subsequent index.

## The first $n$ blocks

Write \(q=n-1=2^k\), and \(i=jD+r\) with \(0\le r<D\). For \(0\le j\le q\), all bits with \(0\le r<n\) are 1, and the bit at \(r=n\) is 0. The remaining positions have a unique expression \(r=hn+1+s\), \(1\le h<q\), \(0\le s\le q\). Their bit is zero at \(s=q\). For \(s<q\), it is
\[
 \binom{h-1}{j}\binom{h+s}{h}\pmod 2.
\]
Here \(\binom{a}{b}=0\) when \(b>a\).

To verify the formula, use induction in \(i\). At a row start \(r=0\) with \(j>0\), the previous position has bit zero. The two longer steps see the \(s=0\) entries in the final rows of the preceding two blocks, counting a negative block as zero. The sum of their bits is odd by Pascal's identity and \(\binom{q-1}{j-1}\equiv1\pmod2\). Exactly one is 1. For \(1\le r<n\) the two final-row entries are both zero, since \(\binom{q-1+s}{q-1}\) is even for \(1\le s<q\), and the special last entry is zero. Thus the initial run propagates. At \(r=n\) the predecessors at distances 1 and \(n\) are both 1. In the first block the same conclusions follow directly from the seed.

For \(h=1,s<q\), the long predecessors are both 1 when \(j>0\), hence the whole row vanishes. For \(j=0\) just one is 1, and the row alternates, beginning with 1. For \(h>1,s<q\) the long predecessors have the common second factor \(\binom{h-1+s}{h-1}\) and the first factors \(\binom{h-2}{j},\binom{h-2}{j-1}\). If both are 1, then \(\binom{h-1}{j}\) is even, so the horizontal predecessor at \(s-1\) is zero (it is also zero before the row). Thus the three predecessors never all equal 1, and the recurrence is addition modulo two. Pascal's identity in the two coordinates gives the formula. At \(s=q\), the horizontal predecessor vanishes because \(q-1\) has all its first \(k\) binary digits set and \(h>0\); the two others vanish at the ends of the previous rows or at \(r=n\). This proves the claimed initial structure. It stops at the block \(j=q+1\), whose initial run actually disappears.

By the binary form of Lucas's theorem, the product in the preceding formula is odd exactly when every set bit of $j$ occurs in $h-1$ and no set bit of $s$ occurs in $h$. We shall use this description of the marked entries of a row. We call the interval $jD+[0,q]$, for $0\le j\le q$, a header.

## The next three blocks

Put $P=nD+n$ and $T=(n+2)D+3q$.

The block \(j=q\) contains just its header, and the final row of block \(q-1\) vanishes. Consequently block \(n\) has an all-zero header. On \(r=n,\ldots,2n-1\) its bits alternate \(1,0,\ldots,1\), because the two longer inputs are respectively 0 and 1. These are precisely \(a_{r-1}\), from the prefix formula. From \(r=2n\) through the end of the block both the new and the original sequence obey two-input XOR, so \(a_{nD+r}=a_{r-1}\) for \(n\le r<D\). In particular the last \(n\) positions have just the second bit set. Equivalently the shifted rows starting at \(hn+2\), \(1\le h<q\), have bits \([h\mathbin{\&}s=0]\) at offset \(0\le s<q\) and zero at \(s=q\), truncated at the block boundary.

Block \(n+1\) has header \(0,1,\ldots,1\), from the final rows of blocks \(n\) and \(q\). Its row at \(r=n,\ldots,2n-1\) again alternates \(1,0,\ldots,1\); at \(2n,2n+1\) both bits vanish because the two longer inputs agree and the first of these input pairs is \((1,1)\). On every shifted row \(hn+2+s\) it agrees with block \(n\) when \(h\) is odd and vanishes when \(h\) is even. The assertion holds for row 1 by the preceding computation. If \(h\) is even, the preceding row agrees in the two blocks. Its two identical bits and the initially zero horizontal predecessor yield only zero outputs. If \(h>1\) is odd, the preceding current row is zero, so the same XOR rule and zero left boundary reproduce the row of block \(n\). This includes the truncated last row, whose odd index is \(q-1\). Both blocks have the same final \(n\) bits. The \(n+2\) block therefore has zero header, followed on \([n,2n-1]\) by \(0,1,\ldots,0\). Compared with the corresponding \(n+1\) row the bits are complementary, so on \([2n,3n-1]\) the outputs alternate \(1,0,\ldots,1\). Thus \(a_P=a_{P+2}=a_{nD+2n-1}=a_T=a_{T-2}=1\).

## Two representations throughout the initial interval

A witness for $s$ is an unordered pair of marked indices with sum $s$. The two indices of a witness may coincide.

**Proposition.** Every integer $D<s\le(2q-1)D+2q$ has two distinct witnesses. The same holds for every $s>D$ expressible as the sum of two header indices, however large $s$ is.

Put $s=kD+r$ with $0\le r<D$. First consider block zero's marks in the interval $[r-q,r]$ when $r=hn+1+u$, $1\le h\le q-2$, $0\le u\le q$. The anchor $hn+1$ is marked. Let $t$ be the least positive power of two whose bit is missing from $h$. Then $t=2^{v_2(h+1)}$ and $t\le q-h-1$, since the latter is a positive multiple of $t$. If $u\ge t$, the mark $hn+1+t$ also lies in the interval. If $u<t$, the preceding row's final mark lies at $hn-h$, at distance $h+1+u\le q$ from $r$. This formula includes the last header entry $q$ when $h=1$. Thus there are at least two marks in this interval. In the final row $h=q-1$ the anchor is always available, and for $u=0$ the preceding row's final mark also lies in the interval.

For $1\le k\le q$ and $0\le r\le n$, use a header from each of blocks 0 and $k$. There are two distinct splits of every $1\le r\le n$ as the sum of their offsets in $[0,q]$. For $r=0$ one may use block pairs $(0,k)$ and $(1,k-1)$ when $k\ge2$; $k=1,r=0$ is outside the assertion. For the remaining residues, combine two distinct marks in $[r-q,r]$ with the header of block $k$. These pairings are distinct because their smaller indices are below $D$. In the final row write $r=(q-1)n+1+u$. For $k\ge2$, besides the block-zero anchor, use that anchor in block 2 (bit 2 belongs to $q-2$), together with the header of block $k-2$. For $k=1$ and $u>0$, use row $q-2$ in block 1 and row 1 in block zero. Their available offsets include $\{0,1\}$ and $\{0,2,\ldots,q-2\}$, whose sums fill $[0,q-1]$. Choose offsets summing to $u-1$; the two row origins sum to $D+(q-1)n+2$. This is distinct from the pair involving the block-1 header.

For $q<k\le2q-2$ and $r\le2q$, the two different block pairs $(k-q,q)$ and $(k-q+1,q-1)$ each supply a pair of header entries. For $r>2q$, put $R=r-1$. The interval $[R-q,R]$ starts at or beyond $q$. Thus every mark in it transfers by the shift to block $n$ and can be paired with the header of block $k-n$. In all but block zero's final row, the interval contains two marks by the row argument above. In the final row there is always a shifted anchor. For the second witness, mark the unshifted final-row anchor in block $q-2$ and pair it with the header of block $k-q+2$. The unshifted offset $r-((q-1)n+1)$ lies in $[0,q]$ even at $r=D-1$. The two pairs use different blocks.

For $k=2q-1$ and $r\le2q$, blocks $q-1,q$ each supply a header. Their offsets admit two splits for $0<r<2q$. At $r=0$, the last block-$n$ anchor has residue $D-q$; pairing it with offset $q$ in block $q-3$ supplies a second witness by a carry to the next block. At $r=2q$, combine the block-$n$ mark of residue $n$ with the block-$(q-2)$ header of offset $2q-n$.

A sum of two headers outside the range just treated must have $k=2q$ and $0\le r\le2q$. Pairing two members of the same header in block $q$ gives two unordered pairs except at $r=0,1,2q-1,2q$. For $r=0$, use the last block-$n$ anchor and offset $q$ in block $q-2$. For $r=1$ use the mark $(n+1)D+1$ and the start of block $q-2$. For the final two residues, use block $n$'s mark of residue $n$ together with offset $r-n$ in the block-$(q-1)$ header. This proves both assertions.

## Reflection about the target sum

By the initial pair-cover proposition, any sum of two headers already has two unordered witnesses. In particular the argument below may assume at most one header hit, including when a single unordered pair would otherwise produce hits at both its indices. Put \(B=(2q-1)D+2q\). We have \(B-T=(q-4)D-q>0\), and \(D+4L-2=5D+4n-2<T\). Thus the entire reflected calculation through \(T\), including the translated four-shell calculation, is valid for every \(s>B\). Fix such an \(s\), and write \(b_i=a_{s-i}\), also allowing negative \(i\). All recurrence edges used below have base \(i<s\) and nonnegative reflected positions where values are required. On an edge \((i,i+1,i+n,i+L)\), the first bit equals the indicator that precisely one of the other three bits is set. Every interval of \(L\) companion bits at nonnegative indices contains a one, by the gap lemma below.

If consecutive rows \(jD+[0,q]\) and \((j+1)D+[0,q]\) are zero in the reflection, fill \(jD-n+[0,q]\) with zeros from right to left using the edge rule and the known right boundary \(b_{jD}=0\). Repetition shows that if headers \(j,j+1,\ldots,j+h\) vanish, then \([jD-hn,jD+q]\) vanishes. If all headers vanish this gives \([-(n-1)n,q]\), of length \(L-1\), and also \([n+1,D+q]=[n+1,L-1]\) from headers 1 through \(q\). Hence \(b_n=1\). The two horizontal zeros at \(jD,jD+1\) imply \(b_{jD+n}=b_{(j+1)D+n}\) for every \(j<n\), and consequently \(b_P=1\).

The word \((b_0,\ldots,b_{L-1})\) contains only the one at \(n\). Its subsequent support is contained in \(n+\langle D,L-1,L\rangle\), since the largest bit in an edge with three other zeros is zero. Inspect the positions \(n+jL-d\) for \(d=0,1,2\) and \(0\le j\le n-1\), then for \(j=n\) with \(d=1,2\), and finally for \(j=n+1,d=2\). For \(j\ge1\) and at the required positions the parent at distance \(D\) is zero. Indeed a path from \(n\) having \(j\) steps and using \(D\) has deficit at least \(n\) from \(jL\). Shorter paths fall below \(jL-d\). Longer paths are impossible if \(j\le n-1\). At the other three positions a path with \(j+1\) steps would have excess \(q-1,q-2,2q-1\), respectively, above \((j+1)D\). None is a nonnegative sum of \(q,n\); paths with more steps are already too large. Thus the reflected rule at these positions reduces to XOR of the parents at distances \(L,L-1\). Pascal's identity yields \(b_{n+jL-d}=\binom jd\bmod 2\), with initial row \((1,0,0)\) and the points above the upper edge equal to zero where the recursion needs them. In particular \(b_T=\binom{n+1}2\bmod2=1\); here \(T=n+(n+1)L-2\). At \(s\ne P+T\) the two hit indices \(P,T\) give different unordered pairs. At equality use \(P+2,T-2\) for the second pair, which differs since \(T-P=2L-3>4\).

## A single marked header index in the reflection

Write its site as \(jD+u\), \(0\le j\le q\), \(0\le u\le q\). Assume there is just one unordered representation of \(s\). For all post-marker zeros asserted in the exceptional cases below, the partner \(s-(jD+u)\) exceeds \(nD+2n-1\), since these sites are at most \(D+q\) and \(B-(D+q)=(2q-2)D+q>nD+2n-1\). For the general cases a small second marked index will be explicitly identified.

* If \(j\ge1\) and \(u>0\), take the odd integer \(m\) in \(\{j-1,j\}\), so \(1\le m\le q-1\). On \(mD-n+[0,q]\) the right boundary is zero and the two rows of inputs in headers \(m,m+1\) have precisely one set input, at column \(u\). Backward propagation gives \(b_{mD-n}=1\). This is the final Lucas row, column zero, in block \(m-1\), where the original bit is one because \(m-1\) is even.
* If \(j\ge2\) and \(u=0\), let \(h\) be the lowest set bit of \(j-1\), and \(m=j-h\ge1\). At depth \(d\) below the headers, the row \((j-d)D-dn+[0,q]\) consists of a one at column zero and zeros elsewhere. Its right boundary comes from a zero row at depth \(d-1\), and among its two input rows only the one on the right has the asserted impulse. Induction up to depth \(h\) proves \(b_{mD-hn}=1\). This site is the start of the Lucas row \(q-h\) of block \(m-1\), and \(m-1=j-1-h\) is a submask of \(q-1-h\), so its original bit is one.

In either case the second site lies strictly below \(jD+u\), and their sum is at most \((2q-1)D+2q\). Consequently they give distinct unordered pairs.

For \(j=0\), headers 1 through \(q\) force \(b_{n+1},\ldots,b_{L-1}=0\). Suppose first \(2\le u\le q\). Put \(Y_j(v)=b_{jD+n+v}\). The column \(v=0\) propagates \(Y_n(0)=b_P=0\) to every \(j\). Let \(v\) be the even member of \(\{u-1,u\}\). We have \(Y_0(v)=0\). At the edge with base \(v\), if \(v=u\) the output is one and both the horizontal input and \(Y_0(v)\) are zero. If \(v=u-1\), the output vanishes and its horizontal input is one. Either way \(Y_1(v)=1\), propagating unchanged to \(Y_n(v)\) by the other rows. At \(v=q\) the horizontal input in those rows is \(Y_j(0)=0\). The post-marker formula gives \(a_{nD+n+v}=1\), a contradiction. For \(u=0,1\), instead \(Y_j(0)=0\) for \(j\ge1\) and the edge at 0 gives \(b_n=1\). The edge at \(q\) has zero output, horizontal input one and \(Y_0(q)=0\), hence \(Y_1(q)=1\). This propagates across the remaining rows to \(Y_n(q)=1\), again a post-marker hit.

It remains to treat the hit at \(D\). Write \(Y_j(v)\) as above. For \(1\le v<q\) the two horizontal terms vanish in every header. The common value of \(Y_j(v)\) is zero, since at odd \(v\) the original bit at \(n+v\) is one and at even \(v\) the original bit at \(P+v\) is one. Column zero with \(Y_n(0)=0\) gives \(Y_j(0)=0\) for \(j\ge2\) and \(Y_1(0)=Y_0(0)=1\). From \(Y_n(q)=0\), the edge at \(jD+q\) now propagates \(Y_j(q)=0\) through \(j\ge2\), then forces \(Y_1(q)=1\) because its horizontal neighbor is \(Y_1(0)=1\).

Headers 2 through \(q\) force \([D+2n+1,2D+q]\) to vanish. Thus for \(n+1\le i<D\), the long successor \(b_{i+L}\) vanishes and \(b_i=b_{i+1}\mathbin{\mathrm{xor}}b_{i+n}\). Beginning with \(b_D=1\) and \(b_{D+1},\ldots,b_{D+q}=0\), this gives \(b_i=a_{D-i}\), in particular \(b_{2n}=a_{(q-2)n+1}=1\). The edge at \(n\) has output one, horizontal term zero, and term at \(2n\) one; it forces \(b_{D+2n}=0\). The length-\(L\) word starting at \(D\) therefore contains exactly three ones, at relative positions \(0,n,2n-1\).

The [symbolic four-shell check](https://github.com/Mapika/open-math-agents/blob/research/kuca-three-even-proof/research/arxiv-1804.09594/kuca_reverse_seed.py) proves this word cannot continue through relative index \(4L-2\). For clarity, every possible one in shell \(j\le4\) has a coordinate \(jD+hn+t\), from one of the three seeds and \(j\) steps of size \(D,L-1,L\). Points below \(L\) that are not seeds are discarded. The check constructs this finite superset, then enforces the eight admissible binary patterns of a recurrence edge. It gives fifteen forced-bit deductions followed by an edge whose output and two inputs are all one. The triples used have \(0\le h\le7\) and \(-6\le t\le1\), in which distinct triples represent distinct integers and lexicographic order agrees with numerical order for \(n\ge17\). The shell superset has \(0\le j\le4\), \(0\le h\le j+2\), \(-j-1\le t\le0\). Every test position in the schedule lies in the stated enlarged box, as checked by the verifier. Shells \(j\ge5\) start at or beyond \(5D>4L-2\). The final edge ends at exactly \(4L-2<s-D\). This rules out the last exceptional header hit.

The deductions are displayed below. A triple $(j,h,t)$ denotes the base $jD+hn+t$ relative to the start of the three-one word. The four entries, from left to right, are the bits at offsets $0,1,n,L$ from the base. A question mark is an undetermined entry. At each line retain exactly the four-bit words whose first entry is one if and only if exactly one of the remaining entries is one. The shell bound just proved fixes the zeros outside the possible support.

| Base | Before deduction | Consequence |
|---|:---:|---|
| $(0, 0, 0)$ | `101?` | entry 4 is 0 |
| $(0, 1, 0)$ | `100?` | entry 4 is 1 |
| $(0, 2, -1)$ | `100?` | entry 4 is 1 |
| $(0, 2, -2)$ | `010?` | entry 4 is 1 |
| $(1, 1, 0)$ | `001?` | entry 4 is 1 |
| $(1, 2, -1)$ | `?11?` | entry 1 is 0 |
| $(1, 2, -2)$ | `001?` | entry 4 is 1 |
| $(1, 1, -1)$ | `000?` | entry 4 is 0 |
| $(1, 2, 0)$ | `100?` | entry 4 is 1 |
| $(1, 3, -2)$ | `110?` | entry 4 is 0 |
| $(1, 3, -1)$ | `100?` | entry 4 is 1 |
| $(2, 2, -2)$ | `001?` | entry 4 is 1 |
| $(2, 3, -1)$ | `?11?` | entry 1 is 0 |
| $(2, 3, -2)$ | `100?` | entry 4 is 1 |
| $(2, 2, -1)$ | `010?` | entry 4 is 1 |
| $(3, 3, -2)$ | `111?` | contradiction |

## The two small parameters and the gap lemma

Every block of \(L\) consecutive bits starting at a nonnegative position has at least one 1. If the first all-zero block began at \(j>0\), then \(a_{j-1}=1\), and the recurrence at \(j+L-1\) has just this one nonzero predecessor. The block starting at zero contains \(a_0\).

For a finite index interval \(I\), mark the indices where \(a_i=1\). Whenever a set \(\{r,r+1,r+n,r+L\}\subset I\) has three marked positions, mark the fourth. Call the interval successful if this procedure produces \(L\) consecutive marks.

Suppose two disjoint intervals are successful, both contained in \([0,K)\). For any \(s\ge2K\), every unordered representation with one index in these intervals has that index strictly less than its partner. If there were at most one representation, in one of the two intervals every original mark would imply \(a_{s-i}=0\). The recurrence at \(s-r\) excludes having a single 1 among the four reflected bits. Thus the zero implication extends to every mark produced by the procedure. A successful interval would give a block of \(L\) consecutive zeros, contradicting the preceding paragraph. This proves that every \(s\ge2K\) has two odd–odd representations. Alternatively three pairwise disjoint successful intervals suffice for every \(s\ge K\), since a single unordered representation then involves at most two original marks.

For $n=5,9$, initialize the marked bits by the three-lag recurrence through $2K$. The two intervals in each line of the table are inclusive. In each interval the marking rule above reaches every site. For $D<s<2K$ the finite check counts the odd pairs $i\le s-i$ and then adds the pairs of even terms with sum $2n+2s$. The minimum is two in each line.

| $n$ | First interval | Second interval | $2K$ | Minimum |
|---:|---:|---:|---:|---:|
| 5 | $[105,364]$ | $[365,624]$ | 1250 | 2 |
| 9 | $[657,1476]$ | $[1477,2296]$ | 4594 | 2 |

For $s\ge2K$ the two disjoint intervals force two witnesses by the gap lemma. This completes the two remaining cases and the proof of the theorem.

**Reference.** Borys Kuca, *Structures in additive sequences*, Acta Arithmetica **186** (2018), 273–300. [Published paper](https://doi.org/10.4064/aa180425-14-8) · [Preprint](https://arxiv.org/abs/1804.09594)

**Verification files.** [Symbolic deductions](https://github.com/Mapika/open-math-agents/blob/research/kuca-three-even-proof/research/arxiv-1804.09594/kuca_reverse_seed.py) · [Finite windows](https://github.com/Mapika/open-math-agents/blob/research/kuca-three-even-proof/research/arxiv-1804.09594/kuca_small_parameters.py)
