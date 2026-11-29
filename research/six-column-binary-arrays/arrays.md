# Six-column binary arrays with row sum two

Let $a(n)$ count ordered $3n$-row binary arrays on six labeled columns, with each row containing two ones and each column containing $n$ ones. We prove the order-three recurrence conjectured by Manuel Kauers and Christoph Koutschan and the prime-power congruence conjectured by Peter Bala. We also derive Václav Kotěšovec's asymptotic for these counts. The [OEIS entry](https://oeis.org/A172572) and [registered problem](https://github.com/lefttosolve2/open-math-agents/pull/65058) give the full polynomials. Kauers and Koutschan give the multinomial sum, diagonal expression, D-finiteness and conjectured operator in §4.2 of their [JIS paper](https://cs.uwaterloo.ca/journals/JIS/VOL26/Koutschan/kout4.pdf). Their six-variable telescoping attempt was stopped after one month. Olivier Roland and Codex published a written proof of both six-column congruences earlier on 29 November 2026, using edge multiplicities, carries and a separate treatment at 2. Their [source report](https://github.com/lefttosolve2/open-math-agents/issues/81667) links the [immutable manuscript](https://github.com/IntelligentRebel/open-math-agents/blob/a07a59606c1054102f9310278712e36904ec78f7/publications/roland-codex/bala-six-column-matrices/bala-matrices.md) and explicitly leaves the recurrence open. Our congruence proof applies to every finite binary row alphabet. The [optimal exponent theorem](optimal.md) gives the sharp modulus in that generality. The separate [binary prime-index formalization](https://github.com/lingbai998/oeis-a172572-supercongruence-lean/tree/d75c95fd25c424123a146a5edf204a908e704068) already proves Bala's first congruence for every prime and all even widths. [Submission #113031](https://github.com/lefttosolve2/open-math-agents/pull/113031) concerns the neighboring family in which a single row entry may equal 2.

The [GPT-6 Astra paper in TommyMaHaoKun’s repository](https://github.com/TommyMaHaoKun/Quod-Erat-Demonstrandum-ex-Machina/tree/b845ee2a3935f28ba5484c2783ad38ad65f4f3d6/binary-matrices-with-prescribed-margins-a172572) published a Hermite-moment proof of the order-three recurrence in October 2026. Our source-level Lean proof instead uses pointing and elimination of adjacent margins. The recurrence and both six-column congruences had prior written proofs. Our work formalizes the complete registration and establishes an optimal exponent for arbitrary finite binary row alphabets.

## The sixth Hermite moment

Write $G$ for a standard normal random variable and define the probabilists' Hermite polynomials by $\sum_{j\ge0}H_j(x)t^j/j!=\exp(tx-t^2/2)$. They obey $H_0=1$, $H_1=x$, $H_{n+1}=xH_n-nH_{n-1}$ and $H'_n=nH_{n-1}$. Taking the Gaussian expectation of six generating functions gives
\[
 \mathbb E\prod_{i=1}^6\exp(t_iG-t_i^2/2)=\exp\!\left(\sum_{i<j}t_it_j\right).
\]
Consequently
\[
 a(n)=\frac{(3n)!}{(n!)^6}\,\mathbb E H_n(G)^6. \tag{1}
\]
The Gaussian product interpretation of matchings with no edge internal to a block is classical. Ismail, Kasraoui and Zeng give it in [§3.2, Theorem 3.1](https://arxiv.org/abs/1112.0970). Here each column supplies a labeled block and each row joins two distinct blocks. Indeed the coefficient of $\prod t_i^n$ on the right is the number of ordered lists of $3n$ allowed rows of total margin $(n,\ldots,n)$ divided by $(3n)!$. The identity also holds coefficientwise by Gaussian moments, without evaluating a series at any nonzero $t_i$.

Let $C_i(n)$ denote the coefficient of $a(n+i)$ in the registered recurrence, including its sign, for $0\le i\le3$. All four are transcribed at the start of [recurrence.py](recurrence.py). Put
\[
 W_i=c(n)C_i(n)\frac{(3n+1)_{3i}}{(n+1)_i^6},\qquad
 c(n)=\frac{(n+1)^5(n+2)^4}{27(3n+1)(3n+2)(3n+4)(3n+5)(3n+7)(3n+8)},
\]
where the parentheses with subscripts denote rising factorials. This common normalization makes the $W_i$ polynomials and is nonzero for all $n\ge1$. Take indeterminates $U,V$, set $h_0=U$, $h_1=xU-nV$, and use $h_{i+1}=xh_i-(n+i)h_{i-1}$. Define $P=\sum_{i=0}^3 W_i h_i^6$. The polynomial identity supplying the recurrence is
\[
 P=\left(\partial_x + nV\partial_U+(xV-U)\partial_V-x\right)Q. \tag{2}
\]
After substitution $U=H_n(x)$ and $V=H_{n-1}(x)$ the right side is $e^{x^2/2}\,d(e^{-x^2/2}Q)/dx$. In particular $H'_{n-1}=xH_{n-1}-H_n$, including $n=1$. Gaussian integration gives zero because a polynomial times $e^{-x^2/2}$ vanishes at both ends of the real line. By (1) the resulting equation is the registered operator times one nonzero common factor.

Here are explicit instructions to reconstruct and check (2). Write $p_{kj}$ for the coefficient of $x^jU^{6-k}V^k$ in $P$ and $q_{kj}$ for that coefficient in $Q$. The required coefficient identity is
\[
 p_{kj}=(j+1)q_{k,j+1}+(k-1)q_{k,j-1}+(7-k)n q_{k-1,j}-(k+1)q_{k+1,j}. \tag{3}
\]
Start with all $q$ zero. At $j=18,17,\ldots,1$, let $r_{kj}$ be left minus right in (3) for the current coefficients. Set $b_0=-r_{0j}$ and $b_2=r_{2j}$. Then assign
\[
 q_{1j}=\frac{p_{1,j-1}-6n b_0+2b_2}{j+4n}.
\]
Recompute the residuals and set $q_{k,j-1}=r_{kj}/(k-1)$ for each $k\in\{0,2,3,4,5,6\}$. Finally put $q_{1,0}=-r_{0,0}$. The verifier expands all four $h_i^6$ and checks every coefficient in (3) in $\mathbb Q(n)$, for $0\le k\le6$, $0\le j\le19$. All other coefficients vanish by degree. The 54 nonzero coefficients of $Q$ have only constant denominators, and none of the reconstruction divisions has a zero denominator at $n\ge1$. Run `python3 recurrence.py` with SymPy installed.

## A prime-power congruence for binary rows

For a finite set $B\subseteq\{0,1\}^d$, let $A_B(M,b)$ count words of length $M$ on $B$ having coordinate sum $b$. For every prime $p$, $r\ge1$, nonnegative integer $M$, and $b\in\mathbb Z_{\ge0}^d$, we have
\[
 A_B(p^r M,p^r b)\equiv A_B(p^{r-1} M,p^{r-1} b)\pmod {p^{2r}}. \tag{4}
\]
The binomial scaling and carry methods for supercongruences are classical. Related results for products of binomials and balanced contingency tables appear in [Straub](https://msp.org/ant/2014/8-8/p07.xhtml) and [Bajaj](https://github.com/rbajaj5/a183068-supercongruence/blob/main/related-results/BalancedMatrixCoefficientQuadraticTower.md). We give the argument because the binary-column margins provide two carries and determine the exceptional sign at $p=2$.

For prescribed multiplicities $v=(v_e)_{e\in B}$ the word count is $T(v)=(\sum v_e)!/\prod v_e!$. If all margins and the length are multiples of $p^R$, put $s=\min(R,\min_e v_p(v_e))$, with the valuation of zero infinite. For the empty alphabet or empty word (4) holds directly. For every $s<j\le R$, put $q=p^j$ and $z_e=v_e\bmod q$. Their positive total is a multiple of $q$. It cannot equal $q$. Otherwise, in each column the sum over rows containing a one is either zero or $q$, hence every active type $e$ has the same bit in that column. Only one type could be active, and its residue is strictly below $q$. Thus $\sum_e z_e\ge2q$. By Legendre's factorial valuation the carry at level $j$ is $\lfloor\sum_e z_e/q\rfloor$; every such level contributes at least two. In particular $p^{2(R-s)}\mid T(v)$.

Unscaled multiplicities on the larger side of (4), meaning those with at least one entry indivisible by $p$, have $R=r$, $s=0$ and contribute zero modulo $p^{2r}$. The remaining multiplicities are precisely $pv$ for the smaller words. It suffices to compare $T(pv)$ with $T(v)$ individually, with $R=r-1$. Put $P=p^{s+1}$ and $U(L)=\prod_{1\le j\le L,\;p\nmid j}j$. Splitting factorials gives
\[
 T(pv)\prod_e U(pv_e)=T(v)U\left(p\sum_e v_e\right). \tag{5}
\]
For $P>2$, all complete blocks of $P$ successive integers starting after a multiple of $P$ have the same product of their $p$-units modulo $P^2$. In fact the quotient of the product in block $h$ by the first block product is
\[
 \prod_{1\le t\le P,\;p\nmid t}(1+hP/t)
 \equiv 1+hP\sum_t t^{-1}\equiv1\pmod {P^2}.
\]
Inversion permutes the units modulo $P$, and pairing $t$ with $P-t$ gives zero sum; a fixed unit would force $P\mid2$. All arguments of $U$ in (5) are multiples of $P$ and both sides use the same number of blocks. Equation (5) and the preceding valuation give $T(pv)\equiv T(v)\pmod {p^{2r}}$.

For $P=2$ one has $p=2$, $s=0$, and $U(2a)\equiv(-1)^{\binom a2}\pmod4$. Hence the factor $U(2\sum v_e)/\prod U(2v_e)$ is congruent to $(-1)^{\binom t2}$ modulo 4, where $t$ is the number of odd entries. If the sign is positive we are done. If $R=0$ and the sign is negative then $t\ge2$, and the first binary carry already makes $T(v)$ even. If $R\ge1$ the total length is even, so $t$ is even; its first carry is $t/2\ge2$. A negative sign rules out $t=4$, giving a first carry of at least three. The remaining $R-1$ required levels contribute two each, so $2^{2R+1}\mid T(v)$. The ratio in (5) is odd, which provides the remaining factor 2 in the difference. This proves (4) at every prime.

Specialize to the fifteen weight-two rows with $M=3n$ and $b=(n,\ldots,n)$ to obtain Bala's second conjecture. Taking $r=n=1$ gives the first: an array at $n=1$ is an ordered list of three disjoint unordered column pairs exhausting all six labels, so there are $6!/(2!)^3=90$ possibilities.

## Asymptotic

Under independent uniform choice of each row, take the first five coordinates as a lattice random vector $Z$. Its covariance matrix has diagonal $2/9$ and off-diagonal $-2/45$, and its mean is $(1/3,\ldots,1/3)$. The differences of possible rows generate $\mathbb Z^5$: comparing the two edges $(i,k)$ and $(6,k)$ gives the $i$th unit vector whenever $k\notin\{i,6\}$. Thus the full-rank lattice local central limit theorem applies at the exact mean of the $3n$-step sum. Equivalently, Fourier inversion integrates the characteristic function on $[-\pi,\pi]^5$; the lattice condition forces modulus strictly smaller than one off the origin in the torus, and the centered expansion there is $1-u^T\Sigma u/2+O(|u|^3)$. Rescaling $u$ by $\sqrt{3n}$ gives the Gaussian integral by dominated convergence, using $\exp(-c n|u|^2)$ as a local majorant. The sixth margin then follows from the total number of ones. The covariance eigenvalues are $4/15$ four times and $2/45$ once. Therefore
\[
 a(n)\sim\frac{15^{3n}}{(6\pi n)^{5/2}\sqrt{(4/15)^4(2/45)}}
 =\frac{3^{3n+1/2}5^{3n+5/2}}{128\pi^{5/2} n^{5/2}},
\]
the formula recorded by Kotěšovec.
