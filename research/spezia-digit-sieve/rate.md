# A power-saving rate and the joint distribution of digits in Spezia’s sieve

Let $b\ge2$ be fixed. Process the integers from $2$ upward, retaining an integer when no previously retained number divides its base-$b$ digit sum. Write $c_b(n)$ for the number of retained integers with $n$ digits. Spezia conjectured that the ratio of consecutive counts tends to ten in base ten. The following rate holds in every fixed base. [A397047](https://oeis.org/A397047) · [A397046](https://oeis.org/A397046)

Fix a prime $q\mid b$. Let $\delta>0$ be any exponent in the Mauduit–Rivat estimate for primes whose base-$b$ digit sum is divisible by $q$, as specified below. For every fixed $0<\eta<\min(\delta,13/30)$,
$$
\frac{c_b(n+1)}{c_b(n)}=b+O_{b,q,\eta}(n^{-\eta}),\qquad
c_b(n)\ge b^n\exp(-O_{b,q,\eta}(n^{1-2\eta})).
$$
The lower bound means $c_b(n)\ge b^n\exp(-C n^{1-2\eta})$ eventually for a fixed $C>0$.

Choose uniformly from the retained $n$-digit integers and inspect any specified $r$ positions, $1\le r\le n$. Their joint law has total variation distance $O_{b,q,\eta}(\sqrt r\,n^{-\eta})$ from the corresponding law in an unrestricted uniform $n$-digit integer. In particular, any $o(n^{2\eta})$ specified digits are asymptotically independent and uniform on their respective alphabets, including the nonzero leading alphabet when the first position is inspected.

**Allowed sums in short intervals.** Write $D$ for the positive integers divisible by no retained number. For $m\ge b$ its digit sum $s_b(m)$ satisfies $0<s_b(m)<m$, so $m$ is retained precisely when $s_b(m)\in D$. The prime $q$ is retained, since its digit sum equals $q$ if $q<b$, and equals $1$ if $q=b$. Every sufficiently large prime $p$ with $q\mid s_b(p)$ is rejected and is itself in $D$: its only positive divisors are $1$ and $p$.

Since $(q,b-1)=1$, Mauduit and Rivat give the count of these primes through $x$ as $\pi(x)/q+O(x^{1-\delta})$. For fixed $h=x^{1-\eta}$, the ordinary prime count in $(x,x+h]$ is $\gg h/\log x$. Indeed Guth and Maynard’s short-interval theorem applies directly for $17/30<1-\eta\le0.99$. For longer intervals, tile all but $O(x^{0.9})$ of the interval by disjoint intervals of common length $x^{0.9}$; their starting points are asymptotic to $x$, so the uniform bounds of their corollary apply there too. Subtraction of the two endpoint digit-sum estimates costs $O(x^{1-\delta})=o(h/\log x)$. Therefore $(x,x+h]$ meets $D$ for every sufficiently large $x$. [Mauduit–Rivat, Theorem 3, equation (4)](https://annals.math.princeton.edu/wp-content/uploads/annals-v171-n3-p04-p.pdf) · [Guth–Maynard, Corollary 1.3](https://arxiv.org/abs/2405.20552)

**Counting words of one allowed sum.** Temporarily allow leading zeros. Set $x=(b-1)n/2$ and take $k\in D\cap(x,x+x^{1-\eta}]$. Allocate the $n$ positions to digit counts $h_0,\ldots,h_{b-1}$ differing by at most one, so the initial sum is $x+O_b(1)$. Convert zeros to ones or ones to zeros to correct the sum to $k$. This changes $O_b(n^{1-\eta})=o(n)$ entries, within the available supply. The resulting frequencies $u_i=h_i/n$ satisfy $u_i=1/b+O_b(n^{-\eta})$ and $\sum_i(u_i-1/b)=0$. Taylor’s theorem for $u\log u$ near $1/b$ gives
$$
\sum_i u_i\log(bu_i)=O_b(n^{-2\eta}).
$$
Stirling’s formula now counts at least $b^n\exp(-O_{b,q,\eta}(n^{1-2\eta}))$ words of sum $k$, since its logarithmic error $O_b(\log n)$ is absorbed for $\eta<1/2$.

**Uniformity of the observed digits.** Let $U$ be the uniform product law on all length-$n$ strings, $A$ the event that the digit sum is in $D$, and $P=U(\cdot\mid A)$. The preceding bound implies that the relative entropy $D_{\rm KL}(P\Vert U)=-\log U(A)$ is $O(n^{1-2\eta})$. The law $P$ is invariant under every permutation of positions. Partition $\lfloor n/r\rfloor$ disjoint blocks of size $r$ and put the remaining positions in a final block. Subadditivity of Shannon entropy, or equivalently the chain rule for relative entropy against a product law, gives
$$
\lfloor n/r\rfloor\,D_{\rm KL}(P_r\Vert U_r)\le D_{\rm KL}(P\Vert U),
$$
where $P_r,U_r$ are the marginals on any $r$ positions. As $\lfloor n/r\rfloor\ge n/(2r)$, Pinsker’s inequality gives $\lVert P_r-U_r\rVert_{\rm TV}=O(\sqrt r\,n^{-\eta})$.

Let $B$ be the event that the first digit is nonzero. Its $P$-probability tends to $1-1/b$ by the one-digit bound, and its $U$-probability equals $1-1/b$. To compare $P(\cdot\mid B)$ and $U(\cdot\mid B)$ on any selected positions, adjoin position one to that selection if necessary. For every event on the selected positions, both its intersection with $B$ and $B$ itself have probability discrepancies bounded by the total variation bound for the enlarged selection. Dividing by $P(B)$ bounds the conditional discrepancy by twice that bound divided by $P(B)$. The survivor count is $b^n U(A)P(B)$, yielding its stated lower bound. The conditional law $P(\cdot\mid B)$ is exactly uniform among the retained integers for $n\ge2$.

**Consecutive lengths.** Marking a zero inserted after any digit gives a bijection from retained length-$n$ words with one of their $n$ positions chosen to retained length-$(n+1)$ words with one zero marked, for $n\ge2$. Erasing the mark preserves the first digit and the sum. Hence $c_b(n)/c_b(n+1)$ is the expected fraction of zeros among the $n$ trailing digits of a uniform retained length-$(n+1)$ word. Each trailing position has zero probability $1/b+O(n^{-\eta})$ by the preceding estimate, uniformly in its position. Taking reciprocals proves the rate.
