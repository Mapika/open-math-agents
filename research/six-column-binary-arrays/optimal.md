# The optimal prime-power exponent for binary row alphabets

For a finite set of distinct binary rows $B$, write $A_B(M,b)$ for the number of ordered words of length $M$ with vector of column sums $b$. Fix a prime $p$ and $r\ge1$. The largest integer $E$ for which every choice of $B,M,b$ satisfies
\[
 A_B(p^rM,p^rb)\equiv A_B(p^{r-1}M,p^{r-1}b)\pmod {p^E}
\]
is
\[
 E(p,r)=\begin{cases}
 2r+1,&p=2,\ r\ge2,\\
 2r,&\text{otherwise}.
 \end{cases}
\]
The examples below allow the alphabet and dimension to depend on $p$ and $r$. The lower bound $2r$ for all alphabets and its application to [Hardin's six-column enumeration](https://oeis.org/A172572) are proved in [the accompanying paper](arrays.md). We establish the extra dyadic power and give explicit alphabets attaining each exponent.

## The extra dyadic power

We use the multiplicity notation of the accompanying proof. For any profile $v=(v_e)$ write $T(v)=(\sum v_e)!/\prod v_e!$. Its binary valuation is the sum over all $j\ge1$ of the carries
\[
 c_j(v)=\left\lfloor\frac{\sum_e(v_e\bmod 2^j)}{2^j}\right\rfloor.
\]
If the length and all margins are divisible by $2^R$ and at least one $v_e$ is odd, the binary-column argument gives $c_j\ge2$ for $1\le j\le R$. When $R\ge1$, it also gives $c_{R+1}\ge1$, since each remainder modulo $2^{R+1}$ is at least its remainder modulo $2^R$ and their sum at level $R$ is at least $2^{R+1}$. Thus unscaled profiles at level $r$ have valuation at least $2r+1$.

Consider now a doubled profile $2v$, with $R=r-1\ge1$ and $s$ the smaller of $R$ and the common binary valuation of the entries of $v$. Empty or zero profiles have identical weights on the two sides. For $s\ge1$, put $P=2^{s+1}$. The odd residues of a block of length $P$ form disjoint pairs $t,P-t$, since $P/2$ is even. Their translated products satisfy the exact identity
\[
 (hP+t)(hP+P-t)-t(P-t)=h(h+1)P^2.
\]
The right-hand side is a multiple of $2P^2$. Every block therefore has the same odd-unit product modulo $2P^2$. The factorial splitting identity (5) of the accompanying paper and $v_2(T(v))\ge2(R-s)$ give
\[
 2^{2(R-s)+2(s+1)+1}=2^{2r+1}\mid T(2v)-T(v).
\]
The cancellation in (5) is by an odd denominator and preserves the modulus.

For $s=0$ let $t$ be the number of odd entries of $v$. If the unit-product ratio is $1$ modulo 4, the bound $v_2(T(v))\ge2R+1$ from the next carry gives $2r+1$ powers in the difference. If the ratio is $-1$ modulo 4, it has sign $(-1)^{\binom t2}$, as proved in the accompanying paper. The total length is even, so $t$ is even, and $c_1=t/2\ge2$. This sign excludes $t=4$, hence $c_1\ge3$. Including $c_{R+1}\ge1$ and $c_j\ge2$ at $2\le j\le R$ gives $v_2(T(v))\ge2R+2$. The two unit products agree modulo 2, giving one more power as required. This also covers $R=1$, where the first and next carries are distinct. Summing over profiles proves the improved bound.

## An attaining alphabet at each depth

Let $q=p^r$. Form two identical bags of labeled tokens. Each bag has $p$ tokens of weight $1$ and $p-1$ tokens of each weight $p^i$ for $1\le i<r$. Each bag has weight $q$. Introduce one binary column for each subset of the combined tokens whose weight is $q$. Every token is a row, with entry one in each column whose subset contains it. The rows are distinct. Indeed, choose exactly half the tokens of each weight in constructing a subset of weight $q$. This choice can include any specified token and omit a different specified token, including two of the same weight.

Suppose a profile of these rows gives every column the same sum $w$. Two tokens of equal weight have equal multiplicities, since some half-by-weight selection contains the first and omits the second and they can then be exchanged. Denote their common multiplicity at weight $p^i$ by $u_i$. For $0\le i<r-1$ one can choose a weight-$q$ subset containing $p$ tokens of weight $p^i$ and omitting a specified token of weight $p^{i+1}$. For $i=0$ take half in each weight class. For $i>0$ start with the same half selection, remove all its tokens of weights below $p^i$ (their total is $p^i$), and add one extra token of weight $p^i$. In both cases exchange the $p$ selected tokens for one omitted token of the next weight. Comparing the two column sums gives $u_{i+1}=pu_i$. Every column therefore has sum $q u_0$.

Take $M=2$ and every target margin equal to $1$. At the smaller scale $p^{r-1}$ there is no profile since $q u_0=p^{r-1}$ is impossible. At the larger scale the unique profile gives each token its own weight as its multiplicity. Its total length is $2q$, so it does occur. The difference of the two word counts equals its single multinomial coefficient. At every $1\le j\le r$ the sum of the residues of this profile modulo $p^j$ is exactly $2p^j$: in one bag precisely the tokens of weights below $p^j$ contribute, with total $p^j$. Thus the first $r$ carries each equal 2. For odd $p$, all higher carries vanish because the total length $2q$ is below $p^{r+1}$. For $p=2$, level $r+1$ contributes one carry, and every subsequent level contributes zero. The valuations are exactly $2r$ and $2r+1$, respectively.

For the remaining case $p=2,r=1$, take the one-column alphabet $B=\{0,1\}$, $M=2$ and $b=1$. The difference $\binom42-\binom21=4$ has valuation two. These examples give the claimed optimal exponents.
