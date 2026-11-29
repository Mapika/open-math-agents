# Four dyadic counts for shortest binary superstrings

Write \(b(n)\) for the number of shortest binary words containing the ordinary base-two representations of \(1,\ldots,n\) as contiguous subwords. Words are linear, including their initial and final bits. For \(N=2^k\) and \(k\ge3\), the sets of shortest words at \(N-3\) and \(N-2\) are equal. In particular
\[
 b(N-3)=b(N-2)=b(N-1)=b(N)=2^{\,2^{k-1}-k}.
\]
The last three counts also agree for \(k=2\). For \(k=1\), \(b(2)=1\). These give all three assertions in Scheuerle's conjecture. The new part is the equality of the first two sets. The remaining bijections and length equalities were proved earlier. [Original conjecture, OEIS A175809](https://oeis.org/A175809) · [Registered statement](https://github.com/lefttosolve2/open-math-agents/pull/72488) · [Earlier three-endpoint proof](https://github.com/Mapika/open-math-agents/blob/7f1aceb990a20587f74c54362421ef0f38b02236/research/binary-superstring/counts.md).

### The missing endpoint

Fix \(k\ge3\). Each required \(k\)-bit word begins with 1. In a common superstring choose one occurrence of each such word and reserve its leading 1 followed by its initial run of zeros (at most \(k-1\)). The reserved intervals are disjoint. Distinct \(k\)-bit words cannot start at the same position, and the interior of each interval consists of zeros.

Across all \(2^{k-1}\) words beginning with 1, the total reservation is
\[
 2^{k-1}+2^{k-2}+\cdots+1=N-1.
\]
Indeed, the \(j\)-th position after the leading 1 is reserved precisely when the prefix is \(10^j\). At \(N-3\) the two omitted \(k\)-bit words are \(1^k\) and \(1^{k-1}0\). Each would reserve just one bit, so exactly \(N-3\) positions have been reserved.

The shorter word \(1^{k-1}\) is required, since it represents \(2^{k-1}-1\). Its first 1 cannot be a chosen start: neither possible continuation of that prefix is a required \(k\)-bit word. As every reserved 1 is a chosen start, this position is unreserved. Consequently every common superstring for \(N-3\) has length at least \(N-2\). The earlier endpoint construction at \(N-2\) gives a common superstring of length \(N-2\), which also works at \(N-3\). Thus the bound is exact at both inputs.

Take any shortest word at \(N-3\). Exactly one bit is unreserved. A run of at least \(k\) ones would give two starts of \(1^{k-1}\), both unreserved. An occurrence of \(1^{k-1}\) ending at the very end would leave its last \(k-1\) positions unreserved, since all of them are ones and none has enough remaining room to start a \(k\)-bit word. Both alternatives are impossible, using \(k-1\ge2\). Therefore the required \(1^{k-1}\) is followed by 0 and yields \(1^{k-1}0\), the representation of \(N-2\). Every shortest word at \(N-3\) also works at \(N-2\). The reverse inclusion follows from containment of the requirements and equality of their minimum lengths.

### The other counts

For \(k\ge2\), the earlier proof shows that the minimum lengths at \(N-2,N-1,N\) are \(N-2,N-1,N\). The bijections lengthen the unique run of \(k-1\) ones by one, then append a final zero. At \(N\), wrapping a shortest word around a circle gives a binary de Bruijn cycle of order \(k\); the inverse cuts immediately after the unique \(0^k\). Each symbol is distinguished and cycles are counted up to rotation. The classical number of such cycles is \(2^{2^{k-1}-k}\). Finally the unique shortest word at \(n=2\) is \(10\), giving the \(k=1\) case of the registered conditional assertion. [Earlier proof of the bijections](https://github.com/Mapika/open-math-agents/blob/7f1aceb990a20587f74c54362421ef0f38b02236/research/binary-superstring/counts.md) · [N. G. de Bruijn, *A combinatorial problem* (1946)](https://pure.tue.nl/ws/portalfiles/portal/4442708/597473.pdf).

### Independent formalization

On 29 November 2026 at 12:51 UTC, before this note was posted, npnelson submitted a complete independent Lean proof of the registered statement. It includes both the cut-cycle characterization and the classical enumeration. Our three-larger-endpoint note linked above predates that submission. [npnelson’s full Lean proof, PR #91000](https://github.com/lefttosolve2/open-math-agents/pull/91000).
