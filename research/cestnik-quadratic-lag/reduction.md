# One-sided jumps in Cestnik’s quadratic-lag sequence

For the five initial zeros, write the recurrence on positive indices as
\[
 a(t)=1+a(p(t)),\qquad p(t)=\max(1,t-5-a(t-1)^2)\quad(t\ge6).
\]
The maximum gives the literal convention of the [registered statement](https://github.com/lefttosolve2/open-math-agents/pull/73650), where an index below one reads the first entry, zero. The results also apply to the [original OEIS recurrence](https://oeis.org/A339932) wherever its referenced indices are positive.

Let \(f(t)=(3t)^{1/3}\). For each positive \(n\) define \(D_+(n)\) as the maximum of zero and \(a(t)-a(t-1)\) over \(2\le t\le n\); define \(D_-(n)\) by reversing the difference. At every cutoff,
\[
 f(n)-3-D_-(n)\le a(n)\le f(n)+D_+(n).
\]
Moreover, the following three assertions are equivalent:
1. \(a(n)/f(n)\to1\).
2. \((a(n)-a(n-1))_+=o(n^{1/3})\).
3. \((a(n-1)-a(n))_+=o(n^{1/3})\).

The remaining question is whether the actual orbit satisfies either single-step estimate. The source's measured local width is evidence about finite samples.

**Finite inequalities.** Starting at \(n\) of height \(k=a(n)\), follow its parents to height zero. The visited indices \(t_k=n,t_{k-1},\ldots,t_0\) have heights \(k,k-1,\ldots,0\), and \(1\le t_0\le5\). At each positive height \(i\),
\[
 (i-D_+(n))_+\le a(t_i-1)\le i+D_-(n).
\]
The edge length is at most \(5+a(t_i-1)^2\); for \(i\ge2\) it equals this quantity because its parent has positive height. If \(n\ge6\) then \(D_+(n)\ge1\) from the first positive term, so omitting the last possibly truncated edge loses no square in the bound
\[
 n\ge\sum_{i=1}^k(i-D_+(n))_+^2\ge (k-D_+(n))_+^3/3.
\]
The last comparison sums unit intervals under the increasing square function. For the reverse bound put \(D=D_-(n)\). Then
\[
 n\le5+\sum_{i=1}^k(5+(i+D)^2)
 \le 5+\int_{D+3}^{k+D+3}u^2\,du\le(k+D+3)^3/3.
\]
Indeed, each \(5+(i+D)^2\le(i+D+2)^2\) compares with the integral over the following unit interval. The initial cases \(n\le5\) satisfy both inequalities directly.

**One-sided growth forces the other side.** Put \(L=\liminf a(t)/f(t)\) and \(U=\limsup a(t)/f(t)\), allowing infinity. For every positive finite \(b>U\),
\[
 L\ge b^{-2}.
\]
To see this, eventually \(a(t-1)\le b f(t)\). Hence \(p(t)/t\to1\), the truncation disappears, and \(f'(u)=1/f(u)^2\) gives \(f(t)-f(p(t))\le b^2+o(1)\). For any fixed \(\epsilon>0\) telescope this upper bound along the parent chain while its index exceeds a fixed cutoff \(T\). There are at most \(a(n)\) such edges, and the remaining value of \(f\) is bounded by \(f(T)\). Thus \(f(n)\le(b^2+\epsilon)a(n)+f(T)\). Take the lower limit and then let \(\epsilon\downarrow0\).

For every positive finite \(c<L\),
\[
 U\le c^{-2}.
\]
Indeed \(a(t)\to\infty\) here, so eventually \(a(t)>1\) and the edge to its positive-height parent is untruncated. For large \(t\), \(a(t-1)\ge c f(t)\), using \(f(t-1)/f(t)\to1\) and the strict slack in \(c<L\). The decreasing derivative gives \(f(t)-f(p(t))\ge (5+a(t-1)^2)/f(t)^2\ge c^2\). Telescope to the fixed cutoff again, this time with at least \(a(n)-\max_{s\le T}a(s)\) edges. This proves the upper limit bound.

Consequently \(L\le1\le U\), including the cases of infinite upper limit or zero lower limit. If either \(L>0\) or \(U<\infty\), both hold and \(U^{-2}\le L\le U\le L^{-2}\). Either \(U\le1\) or \(L\ge1\) alone forces convergence to one. If the positive increments are \(o(n^{1/3})\), their running maximum is also \(o(n^{1/3})\) by separating off any fixed finite prefix. The upper finite envelope now gives \(U\le1\). The same argument with the negative increments and the lower envelope gives \(L\ge1\). Conversely, convergence to one implies \(a(n)-a(n-1)=o(n^{1/3})\) by subtraction since \(f(n)-f(n-1)=o(n^{1/3})\). This proves the equivalences. Under each equivalent condition the parent stays positive without truncation for all sufficiently large indices. Absence of earlier truncation is a separate finite-index issue.

**A first-occurrence bound without assumptions on jumps.** Let \(H(k)\) be the first index of height \(k\). Then
\[
 H(k+1)\le 6+k(5+k^2)\qquad(k\ge0).
\]
If no height \(k+1\) has appeared through this cutoff, no larger height has appeared either, by following parents. Every edge of the cutoff's ancestry has length at most \(5+k^2\), and there are at most \(k\) edges ending at an initial zero of index at most five. Their lengths could reach at most \(5+k(5+k^2)\), a contradiction. The OEIS entry states occurrence of all heights and lists early first indices.
