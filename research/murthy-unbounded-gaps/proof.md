# Unbounded gaps in Murthy's prime-signature sequence

Start at $1$. From $x$ select the least $y>x$ coprime to $x$ whose multiset of prime exponents differs from that of $x$. The gaps on this orbit are unbounded, as conjectured by Franklin T. Adams-Watters in 2006. Each fixed gap bound is exceeded arbitrarily late. The sequence exists indefinitely. A composite $x>1$ can always take a larger prime, and a prime $x$ can take the square of a different larger prime. The integer $1$ can take $2$. [A077214](https://oeis.org/A077214) · [registered statement](https://github.com/lefttosolve2/open-math-agents/pull/15442)

Write $\omega$ for the number of distinct prime factors and $\Omega$ for the number counted with multiplicity. On squarefree integers, the whole signature is determined by $\omega=\Omega$. We use two estimates with different orders of magnitude.

**One forced coincidence.** Fix a squarefree even $P$. There are arbitrarily large $x$ for which at least
$$
\gg_P \frac{x}{\sqrt{\log\log x}\,(\log\log\log x)^2}
$$
integers $n\in[x,2x)$ satisfy $P\mid n$, both $n,n+1$ squarefree, and $\omega(n)=\omega(n+1)$.

To see this, use Tao and Teräväinen's equation (4.5), including its two prescribed small-prime parts. Fix a large $X$, set $w=\lfloor\log\log\sqrt X\rfloor$, and take $d_0=P$, $d_1=1$, $l=\omega(P)$. For every $x\in[\sqrt X,X]$, the admissible range $w\le\log\log x$ holds, and, once $X$ is large enough, $P$ is $w$-smooth and satisfies their bound (4.4). They count
$$
 n_{\le w}=P,\qquad(n+1)_{\le w}=1,\qquad
 \Omega_{>w}(n)=\Omega_{>w}(n+1)-l .
$$
Here the small-prime part includes the full power of each prime up to $w$. The last equality therefore gives $\Omega(n)=\Omega(n+1)$. The density main term in (4.5) is
$$
 \kappa=\frac{\varphi(P)}{2\sqrt{\pi\log\log X}\,P^2}
  \prod_{p\le w,\;p\nmid P}\left(1-\frac2p\right)
 \asymp_P \frac{1}{\sqrt{\log\log X}\,(\log w)^2}.
$$
The prime $2$ divides $P$, and Mertens' estimate applies to the remaining product. The integrated absolute error in (4.5), with measure $dx/x$, is $o(\kappa\log X)$. Since the interval has logarithmic measure $(\log X)/2$, some $x$ has count at least $\kappa x/2$. Among its integers the total with $p^2\mid n(n+1)$ for some $p>w$ is $O(x/w+\sqrt x)$, by summing $2(x/p^2+1)$ up to $\sqrt{2x+1}$ and using coprimality of consecutive integers. This is $o(\kappa x)$. All remaining integers counted have the stated squarefree signatures. [Tao–Teräväinen, §4, (4.4)–(4.5), v2](https://arxiv.org/abs/2512.01739v2)

**Two nearby coincidences.** For any four distinct fixed integer shifts, the number of $n\in[x,2x)$ with
$$
 \omega(n+h_1)=\omega(n+h_2),\qquad \omega(n+h_3)=\omega(n+h_4)
$$
is $O_{\boldsymbol h}(x/\log\log x)$. The same estimate holds for three distinct shifts whose three counts agree.

We give the details since the product of four consecutive linear polynomials can have a fixed prime divisor. Split the integers into progressions $n=Dv+b$ with $D=2^a3^a$, where both $2^a$ and $3^a$ exceed every pairwise shift difference in absolute value. In each class put $g_i=\gcd(D,b+h_i)$ and $F_i(v)=(Dv+b+h_i)/g_i$. These are distinct up to scalar multiples, primitive and irreducible. Their product has no fixed prime divisor. For $p=2,3$, only the indices with $p^a\mid b+h_i$ can have nonconstant $F_i\bmod p$, and there is at most one such index. All other $F_i$ are nonzero constants modulo $p$. For $p\ge5$ at most four residues can be roots. Dividing by $g_i$ changes $\omega$ by an integer from $0$ to $2$.

Let $L=\log\log x$ and $b_k=e^{-L}L^{k-1}/(k-1)!$ for $k\ge1$. Tenenbaum's Theorem 1, formula (2) and remark (ii), bounds the number with any specified $\omega(F_i(v))=k_i$, $1\le k_i\le 5L$, by $O_{\boldsymbol h}(x\prod_i b_{k_i})$. To apply its dyadic interval restriction one can enlarge the $v$ interval to a bounded number of dyadic intervals of comparable size. Their $\log\log$ parameters differ from $L$ by $O_D(1/\log x)$, harmless uniformly in this range. Use $R=6$ there. The tail in which some $k_i>5L$ has size $O_{\boldsymbol h}(x\log x/2^{5L})$, since $2^{\omega(m)}\le\tau(m)$ and the divisor summatory bound gives $\sum_{m\le 3x+O_{\boldsymbol h}(1)}\tau(m)\ll x\log x$. Each $F_i$ is injective and positive for these arguments.

In the four-shift case both designated pairs must have $|k_i-k_j|\le2$. The $b_k$ sum to one, and Stirling's formula gives $\max_k b_k\ll L^{-1/2}$. Each pair costs at most $5\max_k b_k$ in the sum, giving $O(1/L)$ for the two pairs together. In the three-shift case sum over the first coordinate and constrain each of the other two to lie within two of it, again obtaining $O(1/L)$. There are only $D$ residue classes. [Tenenbaum, Théorème 1 and remarque (ii)](https://arxiv.org/abs/1710.04877)

**Forcing a gap on the orbit.** Suppose that beyond some fixed index all successive jumps are at most $K$, increasing $K$ to at least $3$ if necessary. Set $P=\prod_{p\le K}p$. From the first estimate choose an arbitrarily large candidate $n$ for which
$$
 \omega(n-1)\ne\omega(n),\qquad
 \omega(n-1)\ne\omega(n-d)\quad(2\le d\le K+1).
$$
Indeed the first forbidden coincidence, together with $\omega(n)=\omega(n+1)$, is a three-shift event; each of the other forbidden coincidences gives a four-shift event. Their union has size $O_K(x/\log\log x)$, smaller than the lower bound for candidates.

The last orbit term below $n-1$ is $n-d$ with $2\le d\le K+1$, by the assumed bound and the growth of the orbit. Its gcd with $n-1$ is $\gcd(n-1,d-1)=1$: each prime dividing $d-1$ divides $P$ and thus $n$. The two signatures differ because their numbers of distinct factors differ. Consequently the first orbit term at or above $n-1$ must equal $n-1$. Its immediate successor is $n$, again by coprimality and the strict signature difference. But $n+1$ has exactly the same signature as $n$, and $\gcd(n,n+j)>1$ for every $2\le j\le K$. The next jump exceeds $K$, a contradiction.

Adams-Watters proposed using a multiple of all small primes with the same signature as its successor; the two-coincidence estimate forces that candidate onto the orbit. GGPY and their successors had already established infinitely many adjacent pairs with prescribed equal exponent patterns. Those theorems concern pairs in the integers. Amiram Eldar's earlier table of 10,000 orbit terms already contradicts Murthy's separate 2002 proposed maximum of seven. The unbounded-orbit conjecture is the one registered. [GGPY](https://arxiv.org/abs/0803.2636) · [2021 sequel](https://arxiv.org/abs/2003.03661) · [Eldar's table](https://oeis.org/A077214/b077214.txt)
