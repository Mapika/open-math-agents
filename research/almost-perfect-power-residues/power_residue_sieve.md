# Power residues and the odd part of an almost perfect number

**STATUS: PARTIAL.** Let $\sigma(n)$ denote the sum of all positive divisors of
$n$. An almost perfect number satisfies $\sigma(n)=2n-1$. We study the
possible odd roots of numbers of the form $2^r b^L$, with $b>1$ odd,
$r\ge0$, and $L$ fixed. All bounds below concern necessary local
conditions. There is no known example in this family.

## Result

Fix an even squarefree integer $L\ge2$, and write $P$ for its largest
prime factor. There is an explicit set of exceptional odd roots whose count
up to $X\ge3$ is
$$
 O_L\!\left(\frac{X}{(\log X)^{1+(\tau(L+1)-1)/P}}\right).
$$
For every odd root outside that set, a necessary condition for $2^r b^L$
to be almost perfect is $L\mid r+1$. The exceptional set is independent of
$r$. Here $\tau(m)$ counts the positive divisors of $m$.

For sixth powers the local exceptions have the following separate bounds.
Put $k=r+1$.

| Class of $k$ | Upper bound for locally admissible $b\le X$ |
| --- | --- |
| $2\mid k,\ 3\nmid k$ | $O(X/(\log X)^{4/3})$ |
| $2\nmid k,\ 3\mid k$ | $O(X/(\log X)^{3/2})$ |
| $\gcd(k,6)=1$ | $O(X/(\log X)^{5/3})$ |

In each row a single computable set of roots covers *all* exponents in
that row. For example, an odd prime factor of $b$ occurring exactly once
and congruent to $58,123,144,148,171$, or $199\pmod{211}$ forces
$3\mid k$. These six classes have order seven modulo 211, while 2 is a
cubic nonresidue there. Higher multiplicities and the smallest prime factor
are treated below.

## Local obstruction

Write $H_m(t)=1+t+\cdots+t^{m-1}$. If $p^e\parallel b$ and
$m\mid Le+1$, then $H_m(p)\mid\sigma(p^{Le})\mid\sigma(2^r b^L)$.
Consequently, any prime $q\mid H_m(p)$ satisfies
$$
 2^k b^L\equiv1\pmod q.
$$
In particular $q\nmid 2b$. For any prime $\ell\mid L$ with
$\ell\nmid k$, reduction in
$\mathbf F_q^\times/(\mathbf F_q^\times)^\ell$ proves that 2 must be an
$\ell$-th power modulo $q$. This uses only that the quotient has exponent
dividing $\ell$. We may omit finitely many sieving primes, such as
$q\mid 2Lm$, throughout the upper bounds.

For a chosen nonempty set of missing primes $T\subseteq\{\ell:\ell\mid L\}$,
call $q\nmid 2Lm$ bad if 2 fails to be an $\ell$-th power for some
$\ell\in T$. Define $A_{m,T}$ to be the set of odd primes $p$ for
which $H_m(p)$ has no bad prime divisor. In the main result the exceptional
set is the union, over $\ell\mid L$, of the sets of odd $b$ for which
every exponent-one prime factor belongs to $A_{L+1,\{\ell\}}$. The table
uses $A_{7,T}$ for precisely the prime or primes missing from $k$.
Membership can be decided by factoring finitely many integers.

## The sieve on individual prime factors

For $m>1$ coprime to $2L$, the following bounds hold for $x\ge3$.

$$
 \#\{p\le x:p\in A_{m,T}\}\ll_{L,m}x/(\log x)^{1+h},\qquad
 h=\delta(\tau(m)-1).
$$
For a singleton $T=\{\ell\}$, take $\delta=1/\ell$. For $L=6$
and $T=\{2,3\}$, take $\delta=2/3$. Every actual $m\mid Le+1$
is coprime to $2L$.

To see the density used here, for odd $\ell$ put
$K_\ell=\mathbf Q(\zeta_\ell,2^{1/\ell})$.
Eisenstein at 2 gives degree $\ell$ for the radical field, and the
cyclotomic extension has degree $\ell-1$. The splitting field has degree
$\ell(\ell-1)$, and its action on the roots consists of the full affine
group $u\mapsto au+c$ on $\mathbf F_\ell$. Its $\ell-1$ nonidentity
translations are exactly the elements without a fixed point. These correspond
to primes for which 2 has no $\ell$-th root. Its maximal abelian subfield
is $\mathbf Q(\zeta_\ell)$, since the commutator subgroup is the
translation group. Thus $K_\ell\cap\mathbf Q(\zeta_m)=\mathbf Q$ for
$\gcd(\ell,m)=1$, by coprimality of cyclotomic conductors. For $\ell=2$
the quadratic field $K_2=\mathbf Q(\sqrt2)$ gives the same no-root
fraction $1/2$, and its conductor 8 is coprime to $m$.

For the joint sixth-power sieve, $K_3$ has unique quadratic subfield
$\mathbf Q(\sqrt{-3})$, so adjoining $\sqrt2$ gives the direct
product $S_3\times C_2$. The maximal abelian subfield of this compositum
lies in $\mathbf Q(\zeta_{24})$, disjoint from $\mathbf Q(\zeta_m)$.
The good fraction is therefore $(2/3)(1/2)=1/3$. In all the asserted
cases the bad Frobenius condition has fraction $\delta$ independently
of the condition $q\equiv1\pmod d$, for each $d\mid m$.

Sieve the integers up to $x$ for sieve primes $2m<q\le Q=\lfloor\sqrt{x}\rfloor$,
omitting those dividing $2Lm$. Always forbid residue zero. At bad primes
also forbid the nontrivial $m$-th roots of unity, whose number is
$$
 \sum_{d\mid m,\ d>1}\varphi(d)\,\mathbf 1_{q\equiv1\bmod d}.
$$
Indeed, for $q\nmid m$ these roots are precisely the zeros of $H_m$.
Let $\nu(q)$ denote the resulting count, zero at omitted primes. The
Chebotarev Mertens theorem on the fixed compositum gives
$$
 \sum_{q\le y}\frac{\nu(q)}q=(1+h)\log\log y+O_{L,m}(1).
$$
Each divisor $d>1$ contributes $\varphi(d)\delta/\varphi(d)=\delta$.
For the Chebotarev Mertens estimate see [Arango-Piñeros, Keliher and
Keyes, Theorem A](https://arxiv.org/abs/2103.14747).

Here are details of the upper bound to specify the sieve precision. The
arithmetic large sieve bounds the number of unsieved integers by
$(x+Q^2)/H$ up to an absolute constant, where
$$
 H=\sum_{j\le Q}\mu^2(j)\prod_{q\mid j}\frac{\nu(q)}{q-\nu(q)}.
$$
This is the standard sifted-set form of Montgomery's large sieve. In the
untruncated Euler product restricted to $q\le y=Q^c$, normalize the
positive weights to make them a probability measure on squarefree $j$.
Then $\mathbb E\log j=\sum_{q\le y}\nu(q)\log q/q\ll_m\log y$
since $\nu(q)\le m$ and the ordinary prime Mertens bound applies.
Choose fixed $c>0$ small enough that at least half this weight lies on
$j\le Q$, by Markov's inequality. This product is
$\prod_{q\le y}(1-\nu(q)/q)^{-1}\asymp_{L,m}(\log y)^{1+h}$.
Every prime $p\in A_{m,T}$ with $p>Q$ survives. Adding back the at
most $Q$ smaller primes proves the estimate.

## Passing to all roots

The following elementary counting step keeps the full exponent $1+h$.
Let $A$ be any prime set with $\#A(t)\ll t/(\log t)^\kappa$,
$\kappa>1$. Let $f(n)$ indicate that every exponent-one prime factor
of $n$ lies in $A$. All higher exponents are unrestricted. Then
$$
 S(x)=\sum_{n\le x} f(n)\ll_A x/(\log x)^\kappa.
$$
First, partial summation gives $\sum_{p\in A}1/p<\infty$, and
multiplicativity gives $M=\sum f(n)/n<\infty$ by the Euler product.
Put $a(p^j)=f(p^j)\log(p^j)$ for $j\ge1$, with $a=0$ elsewhere.
Then $B(t)=\sum_{d\le t}a(d)\ll t/(\log t)^{\kappa-1}$ for $t\ge3$.
Prime terms follow from the hypothesis. Higher powers contribute at most
$O(\sqrt t(\log t)^2)$, by summing $t^{1/j}\log t$ over $j\ge2$.
Also $\sum_{d\le\sqrt x}a(d)/d=o(\log x)$, since
$\sum_{p^j}f(p^j)/p^j<\infty$ and dominated convergence applies after
division by $\log x$.

For completeness, use strong induction with trial bound $Cx/(\log x)^\kappa$
for integer $x\ge3$, increasing constants on any fixed initial interval.
By decomposing $n$ at exact prime powers and dropping coprimality after
using multiplicativity,
$$
 \sum_{n\le x}f(n)\log n\le\sum_{d\le x}a(d)S(x/d).
$$
For $d\le\sqrt{x}$ the induction bound, with the harmless integer-part
rounding absorbed in a factor depending on $\kappa$, bounds this contribution
by $C\,o(x/(\log x)^{\kappa-1})$.
For $d>\sqrt{x}$, reverse the sums to bound the contribution by
$\sum_{u\le\sqrt{x}} f(u) B(x/u)\ll Mx/(\log x)^{\kappa-1}$.
Since $S(x)\le\sqrt{x}+(2/\log x)\sum_{n\le x}f(n)\log n$,
the first term involving $C$ can be absorbed for all sufficiently large
$x$ independently of $C$. Choosing $C$ for the second term and the
initial interval closes the induction.

Apply this lemma to $m=L+1$, and take the union over the finitely many
prime divisors of $L$ that might be missing from $k$. Squarefreeness
of $L$ turns divisibility by each of its prime factors into divisibility
by $L$. This proves the first assertion. The joint calculation proves
the third row of the table.

## Least odd prime with prescribed exponent divisors

Fix either a singleton $T=\{\ell\}$ for a prime $\ell\mid L$, or $L=6$ and
$T=\{2,3\}$. Let $D$ be a nonempty finite set of permitted integers
$m>1$, each coprime to $2L$. Suppose each $p^e\parallel b$ has
*some* $m\in D$ dividing $Le+1$. Put $h_0=\min_{m\in D}
\delta(\tau(m)-1)>0$. For an almost perfect $2^r b^L$ missing each
prime of $T$ from $k=r+1$, its least odd prime factor satisfies
$$
 \log P^-(b)\ll_{L,D} 2^{k/h_0}.
$$
Indeed, all its primes are in the finite union $\bigcup_{m\in D}A_{m,T}$.
Partial summation bounds the reciprocal sum of union primes $p\ge y\ge3$
by $O_{L,D}((\log y)^{-h_0})$. By multiplicativity, writing
$I=\sigma(b^L)/b^L$,
$$
 I=1+\frac{1-b^{-L}}{2^k-1},\qquad
 \log I\le\sum_{p\mid b}-\log(1-1/p)\le2\sum_{p\mid b}1/p.
$$
As $b\ge3$, also $\log I\gg 2^{-k}$. Comparing the two estimates
at $y=P^-(b)$ proves the claim. This corollary permits unbounded
multiplicities in the prescribed congruence classes.

## Sources and scope

Antalan and Dris give the even almost-perfect odd-square formula and
abundancy restrictions. Shnoudi investigates the quadratic obstruction for
odd almost perfect numbers and sieve bounds on exponent families. Yamada
uses related prime-factor sieves with the opposite deficiency sign. The
present proof applies power-residue conditions at higher powers of the odd
part, and counts the corresponding sets of admissible roots. These bounds
do not decide existence in a residue class. The accompanying checker exercises the local identities only. The asymptotic
bounds follow from the arguments above.
[Antalan and Dris](https://arxiv.org/abs/1602.04248) ·
[Shnoudi's deposited overview](https://doi.org/10.5281/zenodo.23674490) ·
[Yamada](https://math.colgate.edu/~integers/t35/t35.pdf).
