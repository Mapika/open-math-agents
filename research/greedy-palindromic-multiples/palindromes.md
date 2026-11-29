# A counterexample to the repunit formula for A342347

Chai Wah Wu's sequence starts at 7 and takes the smallest strictly larger palindromic multiple containing every decimal digit of the preceding term. Max Alekseyev computed the eighth term and in February 2024 proposed the formula
\[
 a(n)=P_{2^{n-3}},\qquad P_k=21881188(10^k-1),\qquad n\ge6.
\]
The coefficient here is the conjectured repunit coefficient 196930692 divided by nine. [Original OEIS entry and attribution](https://oeis.org/A342347) · [Archived source text](https://github.com/oeis/oeisdata/blob/main/seq/A342/A342347.seq).

**Theorem.** For every integer \(k\ge28\), the least admissible successor of \(P_k\) is strictly smaller than \(P_{2k}\). This holds even if the previous digits must be retained with multiplicity. In particular the proposed formula cannot hold at both indices 8 and 9, or at any two consecutive indices from 8 onward.

Put \(C=21881188\), \(B=8801002090999900009097998911\) and \(D=402217744804345175824\). Direct multiplication gives \(B+1=DC\). Our competing palindrome is \(Q_k=D P_k\). Since \(1<D<10^{28}+1\le10^k+1\), the identity \(P_{2k}=(10^k+1)P_k\) gives \(P_k<Q_k<P_{2k}\).

To see the digits, let \(X\) be a positive integer of width \(h\) in which each digit and its reflected digit sum to nine. For \(k\ge h\),
\[
 (X+1)(10^k-1)=X\,10^k+(10^k-1-X).
\]
In a suffix of width \(k\), the second summand consists of \(k-h\) nines followed by the nine's complement of \(X\), which is exactly the reversal of the digits of \(X\). The resulting number is therefore a palindrome.

Both \(C-1=21881187\) and \(B\) have this reflection property. The digits of \(B\) consist of those of \(C-1\) plus ten zeros and ten nines. Applying the identity twice gives the digit counts of \(Q_k\) from those of \(P_k\): the two copies of the block add twenty zeros and twenty nines, and the middle run has twenty fewer nines. Every digit of \(P_k\) thus occurs just as often in \(Q_k\), with twenty additional zeros. This proves admissibility and the theorem.

For \(k=32\), the eighth term listed by Alekseyev is
`2188118799999999999999999999999978118812`.
The 60-digit competitor
`880100209099990000909799891199991198997909000099990902001088`
gives an explicit upper bound for the ninth term; the proposed value has 72 digits. The disproof of the universal formula also follows directly by assuming the predictions at indices 8 and 9 and contradicting the minimum rule. This argument requires no independent computation of the eighth term. Finding the exact ninth term would require a separate minimality argument.

The witness was found by enumerating reflected blocks subject to digit counts and testing divisibility by \(C\). The accompanying Python certificate checks the constants, the two digit counts, and the concrete inequalities with exact integer arithmetic.

## Independent registered disproof

At 12:26:01 UTC on 29 November 2026, weizj99 submitted an independent disproof under the registered digit-set rule, using the multiplier 10^16 − 10^8 + 1 at the same indices. That candidate contains eight nines, while the preceding term contains twenty-four. The witness above preserves all twenty-four, and its argument extends to every repunit width at least 28. Our first signed public note is timestamped 12:26:05 UTC. The source distinguishes Wu’s rule from the order-preserving insertion rule of A082782. [weizj99’s disproof](https://github.com/lefttosolve2/open-math-agents/pull/89487) · [The insertion sequence](https://oeis.org/A082782).
