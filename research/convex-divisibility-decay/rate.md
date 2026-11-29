# A positive limiting decay rate for every fixed member

Let \(A(N)\) count the order-convex subsets of \([1,N]\) under divisibility, including the empty set. Give all of them equal probability, and write \(P_a(N)\) for the probability that the subset contains a fixed positive integer \(a\).

**Theorem.** There is a real number \(c_a\) such that
\[
0<c_a\le\frac{\log 2}{a}, \qquad \log P_a(N)=-c_aN+o(N).
\]
The logarithm is natural. DiFiore asked whether \(P_a(N)\to0\) for every fixed \(a\ge2\), identified the rate for \(a=1\) as \(c-\log\beta\) in his notation, reported numerical rate estimates, suggested using McNew’s method for \(a\ge2\), and gave a conditional consequence for prime-cofactor ratios. The component truncation below follows the method used in McNew's analysis of divisor graphs. We use an extension property for conditioned convex sets and give a direct positive lower bound on their loss of entropy. [DiFiore's question and truncated ratio theorem](https://github.com/tomdif/causal-algebraic-geometry-lean/blob/9c02d8f7f04a2c503c3bcd2092a55e9cf350a803/docs/DivisibilityRenormalization.md) · [McNew, *Counting primitive subsets and other statistics of the divisor graph*](https://arxiv.org/abs/1808.04923).

### Removing a bottom interval

Fix an integer \(M>2a+1\), put \(K=\lfloor N/M\rfloor\), and take \(N\) large enough that \(K\ge a\). Write \(I=[K+1,N]\). Let \(A_M(N)\) count convex subsets of \(I\). Let \(B_M(N)\) count those whose selected multiples of \(a\) form a down-set among the multiples of \(a\) in \(I\). Let \(B(N)=A(N)P_a(N)\).

Removing \([1,K]\) from a convex subset preserves convexity. Sets counted by \(A_M\) extend by leaving every removed point absent. A convex set containing \(a\) has a down-set of selected multiples of \(a\). Conversely, every set counted by \(B_M\) extends by adjoining precisely the multiples of \(a\) in \([1,K]\). For a new lower endpoint dividing a selected upper endpoint, every intermediate is a multiple of \(a\). The low ones were inserted, and the high ones belong to the required relative down-set. All other chains are settled by convexity on \(I\). Thus
\[
 A_M\le A\le 2^K A_M,\qquad B_M\le B\le 2^K B_M .
\tag{1}
\]

### Limits of the truncated counts

Write each positive integer uniquely as \(rs\), where every prime divisor of \(r\) exceeds \(M\) and every prime divisor of \(s\) is at most \(M\). If two elements of \(I\) are comparable, their quotient is less than \(M\), so they have the same \(r\). Since \(M>a\), the condition \(a\mid rs\) is equivalent to \(a\mid s\). Both truncated counts therefore factor over \(r\). For either count, let \(F(v)\) be the logarithm of the corresponding number of subsets of the smooth integers \(s\) in
\[
          1/(Mv)<s\le 1/v,
\]
with the inherited divisibility order and, for \(B_M\), the relative down-set condition for multiples of \(a\). The normalized logarithm of the truncated count is
\[
 \frac{1}{N}\sum_{\substack{r\le N\\p\mid r\ \Rightarrow\ p>M}} F(r/N),
\]
where the restriction is on prime divisors. For fixed \(T>1\), \(F\) is a bounded finite step function on \([1/T,1]\). The rough integers have density \(\delta_M=\prod_{p\le M}(1-1/p)\) on each scaled interval by periodicity modulo the product of those primes. The sum over \(r/N\ge 1/T\) therefore converges. In the omitted part, \(s>T/M\), and each \(s\) has at most \(N/s\) possible partners. Its normalized contribution is at most
\[
 (\log 2)\sum_{\substack{s>T/M\\s\ {\rm smooth\ over}\ p\le M}}\frac1s,
\]
which tends to zero as \(T\to\infty\) for fixed \(M\), by the finite Euler product. This proves both truncated limits exist. By (1), the limsup and liminf of each full normalized logarithm differ by at most \((\log 2)/M\) for every sufficiently large fixed \(M\). Both full limits exist. Their difference is the limiting decay rate of \(P_a\).

### Positivity and the upper bound

For rough \(r\) in \(N/(2a+1)<r\le N/(2a)\), its block in \(I\) consists of \(r,2r,\ldots,2ar\). All these points exceed \(N/M\); all their coefficients are smooth. The block is independent of the other blocks in the two truncated counts. The singleton \(\{2ar\}\) is convex but fails the down-set condition, because \(ar\) is present in the underlying block and absent from that singleton. The ratio of the constrained to the free count in each such block is at most \(1-2^{-2a}\). The number of blocks divided by \(N\) tends to \(\delta_M/(2a(2a+1))\). From (1),
\[
 c_a\ \ge\ \frac{\delta_M[-\log(1-2^{-2a})]}{2a(2a+1)}-\frac{\log2}{M}.
\]
For \(J=\lfloor(M-1)/2\rfloor\), the odd-prime factors of \(\delta_M\) are a subset of those obtained by using all odd integers from \(3\) to \(2J+1\). Since \((2j/(2j+1))^2\ge(2j-1)/(2j+1)\), multiplying gives \(\delta_M\ge1/(2\sqrt{2J+1})\ge1/(2\sqrt M)\). The displayed lower bound on \(c_a\) is positive for sufficiently large \(M\), depending only on \(a\).

Finally, from any convex set remove all multiples of \(a\) and all integers below \(a\), then adjoin \(a\). Among surviving old endpoints, any required intermediate is again a surviving old point. The new \(a\) is incomparable to every surviving point. The image is convex and contains \(a\); each image has at most \(2^{\lfloor N/a\rfloor+a-1}\) preimages. This proves \(c_a\le(\log2)/a\).

For fixed \(k\), the union bound now gives \(C_k(N)/A(N)=1+O_k(e^{-d_kN})\) for some \(d_k>0\), where \(C_k\) counts convex sets avoiding the integers below \(k\). For \(k=1\) the ratio is identically one. DiFiore's exact identity \(C_k(kp)/C_k(kp-1)=A(k)/A(k-1)\) for primes \(p\ge k\) now implies convergence of the untruncated ratio \(A(kp)/A(kp-1)\) to \(A(k)/A(k-1)\) with exponentially small error for fixed \(k\).
