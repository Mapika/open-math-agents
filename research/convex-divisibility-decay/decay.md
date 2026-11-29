# Fixed integers disappear from random convex subsets of the divisibility poset

Let \(A(N)\) count the order-convex subsets of the integers from 1 to \(N\), under divisibility, including the empty set. Write \(A(0)=1\). Give each such subset equal probability. Thomas DiFiore asked whether every fixed integer \(a\ge2\) has probability tending to zero of belonging to the random subset. He proved this for 1 and showed how the general result would imply a limit law for consecutive counts at prime multiples. [A394685](https://oeis.org/A394685) · [DiFiore’s question and exact truncated identity](https://github.com/tomdif/causal-algebraic-geometry-lean/blob/9c02d8f7f04a2c503c3bcd2092a55e9cf350a803/docs/DivisibilityRenormalization.md).

**Theorem.** For every fixed positive integer \(a\), there is \(c_a>0\) such that for all sufficiently large \(N\),
\[
  \Pr(a\in S)\le \exp(-c_a N/\log N).
\]
In particular, for every fixed positive integer \(k\),
\[
  \lim_{p\to\infty,\ p\ {\rm prime}}
  \frac{A(kp)}{A(kp-1)}=\frac{A(k)}{A(k-1)}.
\]

**Proof.** First fix the least selected integer \(b\). Take all primes \(p>2b\) in \((N/(2b+1), N/(2b)]\); write \(h\) for their number. The block \(D_p=\{p,2p,\dots,2bp\}\) contains all multiples of \(p\) up to \(N\). Distinct blocks are disjoint, and no two elements from different blocks are comparable: a multiple of two of these primes exceeds \(N\), since its quotient by either prime is greater than \(2b\).

Compare subsets of \([b,N]\) containing \(b\) with those avoiding it. Fix a choice \(E\) on all points outside the blocks and outside \(\{b\}\). If an extension with \(b\) exists then deleting that least element preserves convexity, so there is also an extension without it. With \(b\) absent, the choices of subsets of the blocks factor independently for this \(E\). Indeed any triple \(u\mid v\mid w\) meets at most one block. Triples consisting of outside points are already settled by \(E\). Denote the number of admissible choices in block \(p\) by \(L_p\), where \(1\le L_p\le2^{2b}\).

The singleton \(\{2bp\}\) is always one of these choices. The point \(2bp\) is maximal in the ambient interval. Each divisor of it outside its block divides \(2b\). With the smaller points and \(b\) absent, the only possible outside lower endpoint is \(2b\) itself. The quotient from \(2b\) to \(2bp\) is prime, so no intermediate point is required. A selected point outside the block cannot have a divisor from the block. These observations verify all triples affected by the choice.

Inserting \(b\) rules out that singleton because \(b\mid bp\mid 2bp\). For the same \(E\), every with-\(b\) choice is otherwise among the without-\(b\) choices, by deletion of the least element. Thus the ratio of the two counts is at most
\[
 \prod_p (1-1/L_p)\le(1-2^{-2b})^h .
\]
This bound survives summation over outside choices. The number of without-\(b\) sets being compared is at most \(A(N)\), since the entire interval below \(b\) is absent and cannot be intermediate between selected endpoints. Consequently the probability that the numerical minimum is \(b\) is at most \((1-2^{-2b})^h\). By the prime number theorem, \(h\sim N/[2b(2b+1)\log N]\) for fixed \(b\). Finally \(a\in S\) implies that the minimum belongs to \([1,a]\). Summing finitely many exponential bounds proves the first assertion.

For the second, let \(C_k(N)\) count convex subsets avoiding \(1,\dots,k-1\). The first assertion gives \(C_k(N)/A(N)\to1\), by the union bound. DiFiore proved the exact identity \(C_k(kp)/C_k(kp-1)=A(k)/A(k-1)\) for all primes \(p\ge k\). Multiplication by the two factors tending to one proves the displayed limit.

The upper bound above proves decay for every fixed integer; it does not determine the limiting value, or existence, of \(-\log\Pr(a\in S)/N\). DiFiore's stronger bound for \(a=1\) and his exact truncated identity are prior results. McNew's work on divisor graphs gives related asymptotics for component-dependent statistics. [McNew, *Counting primitive subsets and other statistics of the divisor graph*](https://arxiv.org/abs/1808.04923).
