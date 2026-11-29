# Effective denominator bounds for Sigg's integer products

Markus Sigg conjectured that the only unordered pairs of integers $a,b\ge2$ for which
$$
 (3+1/a)^m(3+1/b)^k\in\mathbb Z\qquad(m,k\ge1)
$$
are $(2,7),(2,49),(4,13),(4,2197),(5,8)$. His PARI enumeration fixes the total exponent $m+k$. Here the two exponents are unrestricted. [A356275 and Sigg's program](https://oeis.org/A356275)

**Results.** The five listed pairs exhaust all possibilities with $\min(a,b)\le10\,000$. They also exhaust all possibilities when every prime dividing $ab$ belongs to $\{2,5,7,13\}$, with no bound on either denominator. The exact computation below proves both assertions. The five pairs actually work, with exponent pairs respectively $(1,1),(2,1),(1,1),(3,1),(1,1)$ in the displayed order.

There is an effective global restriction as well. For every fixed positive integer $d$, if $(d+1/a)^m(d+1/b)^k$ is integral, then, for every $\epsilon>0$,
$$
 \log b\ \ll_{d,\epsilon}\ P^-(a)\,a^\epsilon ,
$$
where $P^-(a)$ is the smallest prime divisor of $a$. Consequently each fixed denominator has only finitely many possible partners, effectively computable. Also, for *any* fixed finite set of primes $S$, only finitely many admissible pairs have all their prime factors in $S$, effectively computable. These restrictions leave the unrestricted five-pair conjecture open.

### Removing the two exponents

Write $A=da+1$, $D=db+1$. Since $(a,A)=(b,D)=1$, integrality is equivalent to the simultaneous divisibilities $a^m\mid D^k$ and $b^k\mid A^m$. Sigg gave this criterion for $d=3$. In particular $a,b$ are coprime and each is coprime to $d$. For $p\mid a$, $q\mid b$ put $e_p=v_p(a)$ and $f_q=v_q(b)$. Taking valuations and eliminating $m/k$ gives the exponent-free criterion
$$
 e_p f_q\le v_p(D)v_q(A)\qquad (p\mid a,\ q\mid b). \tag{1}
$$
For sufficiency, these inequalities force all the $v_q(A)$ and $v_p(D)$ in them to be positive. Choose $q$ maximizing $f_q/v_q(A)$ and set $(m,k)=(f_q,v_q(A))$. This gives both divisibilities. In particular one never needs to search over the two exponents.

### Two effective finiteness statements

Write $b=\prod_{q\mid A}q^{f_q}$. Let $E=\max f_q$ and $H=\max_{q\mid A}v_q(A)$. For $p\mid a$, (1) implies $E v_p(a)\le H v_p(db+1)$. Kunrui Yu's theorem for a nonzero $p$-adic logarithmic form, applied to the product with bases $-d$ and the distinct prime divisors of $A$ and respective exponents $1$ and $f_q$, gives
$$
 v_p(db+1)<K\log\max(3,E).
$$
All bases are $p$-adic units and their product to the indicated powers is $-db\ne1$. Bases of exponent zero may be omitted. For these rational bases one can take the following upper bound for the coefficient, with $l$ equal to one plus the number of distinct primes in $A$:
$$
 K=(16e)^{2(l+1)}l^{5/2}(\log(2l))^2
       \frac p{(\log p)^2}\log(\max(3,d))
       \prod_{q\mid A}\log(\max(3,q)).
$$
Here every chosen logarithmic height bound exceeds one, so including unused prime bases only enlarges the bound. This is the rational specialization of Bugeaud's Theorem G, quoting Yu's estimate. [Yu, *p-adic logarithmic forms and group varieties III*](https://doi.org/10.1515/FORUM.2007.009) · [Bugeaud, *Estimates for linear forms in logarithms*, Theorem G](https://www.birs.ca/workshops/2012/12ss131/files/bugeaud_LFL.pdf) · [Bugeaud–Luca, Lemma 3.3](https://nyjm.albany.edu/j/2006/12-12.pdf)

Choose $p=P^-(a)$. The distinctness of the primes matters here: for any $\delta>0$ and all sufficiently large $q$, $(16e)^2\log(\max(3,q))\le q^\delta$. The finitely many smaller primes alter only a constant. Also $l,H=O(\log(2A))$. Hence $K H\ll_{d,\delta}p a^{2\delta}$ after absorbing logarithmic factors. If $C=\max(3,KH)$, the inequality $E\le C\log\max(3,E)$ gives $E\le 2C\log(2C)$ by monotonicity of $x/\log x$ above $e$. Since $\log b\le E\log A$, taking $\delta$ sufficiently small gives the asserted bound. All constants can be calculated.

If instead the prime supports of both $a$ and $b$ are in a fixed $S$, let $E_a,E_b$ denote their respective largest exponents. Take corresponding primes in (1) and apply Yu twice. With an effectively computable $K_S$ depending only on $d,S$, this gives
$$
 E_a E_b\le K_S^2\log\max(3,E_a)\log\max(3,E_b).
$$
As $x/\log\max(3,x)$ is bounded below by a positive absolute constant for integers $x\ge1$ and tends effectively to infinity, each exponent is bounded. Exhaustive application of (1) finishes the algorithm.

### The finite certificates

For $d=3$ and $2\le a\le10\,000$, we have $A\le30\,001$, and $A$ has at most five distinct prime factors: it is coprime to 3 and $2\cdot5\cdot7\cdot11\cdot13\cdot17>30\,001$. Thus $l\le6$, $H\le14$ and $K<10^{37}$ (an integer upper bound is $44^{14}\cdot100\cdot9\cdot30000\cdot11^6$). The logarithmic inequality just proved gives $E<10^{45}$. In the fixed-support computation for $S=\{2,5,7,13\}$ the same $10^{37}$ majorizes each Yu coefficient in both directions. Dividing the product bound by the smaller exponent and using $\log\max(3,x)/x<2$ gives $E_a,E_b<10^{80}$. Both initial bounds are reduced using exact finite-group arithmetic.

Here are the details needed to audit the reduction. Suppose $y=\prod q_i^{u_i}$ and $0\le u_i\le B$. To exclude $v_p(3y+1)\ge t$, work modulo $p^t$. For odd $p$ raise each base $-3,q_1,\dots,q_s$ to $p-1$ and express the resulting principal unit as a power of $1+p$. For $p=2$ square each base and use generator $5$. The script checks every resulting modular identity and the exact generator order. A hypothetical solution gives a nonzero lattice vector $(1,u_1,\ldots,u_s)$ in the kernel of the row of discrete logarithms modulo that order. Divide the coefficients and order by their common gcd. At least one resulting coefficient is invertible unless the congruence is void. If the new order is $Q$, the kernel has index $Q$.

The script uses FLINT to propose a reduced basis, checks that every row is in the kernel, and checks absolute determinant $Q$. The resulting rows therefore span the entire kernel. It computes their Gram–Schmidt squared lengths over the rationals. If all exceed $1+s B^2$, the hypothetical vector cannot exist: its last nonzero integral basis coefficient already gives an orthogonal component of at least that squared length. No assumption about the quality of the lattice reduction enters the certificate.

For fixed $a$, such an exclusion gives $v_p(3b+1)\le t-1$, hence $E\le\lfloor H(t-1)/v_p(a)\rfloor$. Repeating gives final boxes with $E\le70$ in all 6,666 eligible rows (the others have $3\mid a$). Enumerate by the first index attaining the maximum $e/h$, where $e=v_q(b)$ and $h=v_q(A)$. For this pivot the exact remaining condition is
$$
 3b+1\equiv0\pmod{\prod_{p\mid a}p^{\lceil v_p(a)e/h\rceil}}.
$$
The enumeration splits the remaining primes into two groups and matches complementary residues. Every matching product is tested against $b\ge a$. The two groups together visit 3,576,249 partial products.

For fixed $S$, enumerate the 25 unordered ways to choose disjoint, nonempty supports $P,Q\subseteq S$. The same lattice test bounds each $v_p(3b+1)$ by $U_p$ and each $v_q(3a+1)$ by $V_q$. Since $e_p f_q\le U_p V_q$ and each occupied exponent is positive, one may shrink both boxes and repeat. At least one of the two largest exponents is at most $\lfloor\sqrt{(\max U_p)(\max V_q)}\rfloor$. Enumerate that side in both orientations. At a fixed $a$, use its actual $v_q(3a+1)$ values in (1) to bound and check the opposite exponents. Both enumerations return exactly Sigg's five pairs. The supplied Python verifier repeats both computations.
