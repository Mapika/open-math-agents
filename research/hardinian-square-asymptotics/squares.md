# The fixed-parameter asymptotics of square Hardinian arrays

Let $H_r(n,n)$ count the $n\times n$ Hardinian arrays of parameter $r$. The entries are nonnegative integers, starting at zero in the northwest and ending at $n-1-r$ in the southeast. Each step east, south or southeast increases an entry by zero or one, and the entry at $(i,j)$ differs by at most $r$ from $\max(i,j)$ in zero-based coordinates. Dougherty-Bliss and Kauers obtained a determinantal enumeration, proved D-finiteness for every fixed $r$, and conjectured the square asymptotics. Their table gives candidate constants for $0\le r\le5$. Dougherty-Bliss and Spahn subsequently studied the fixed-width rectangular regime. [Hardinian Arrays, EJC 31(2), 2024, Section 3](https://doi.org/10.37236/12358) · [Preprint](https://arxiv.org/abs/2309.00487) · [Rectangular Hardinian Arrays, 2025](https://doi.org/10.1145/3717582.3717589)

**Theorem.** For every fixed integer $r\ge1$, put $m=\binom r2$. Then, as $n\to\infty$,
$$
H_r(n,n)\sim C_r\,4^{rn}n^{-m},\qquad
C_r=\frac{4^{r^2-2r-m}}{3^{r^2}}
\left(\prod_{j=1}^r\frac{\Gamma(j/2)}{\sqrt\pi}\right)^2.
$$
For $r=0$ there is one array. At $r=4$ this gives precisely $4\,256^n/(3^{16}\pi^2 n^6)$, and at $r=5$ it gives $16\,1024^n/(3^{23}\pi^2 n^{10})$. All six constants in the original table agree. Its further suggestion that the constants use only powers of $2,3,\pi$ first acquires another prime at $r=7$, where $C_7=2^{18}5^2/(3^{45}\pi^3)$. [OEIS A365468](https://oeis.org/A365468) · [OEIS A365469](https://oeis.org/A365469)

### From complementary Pascal minors to binomial probabilities

Write $N=n-2$ and use indices $0,\ldots,N$ throughout the finite matrices. The path enumeration of Dougherty-Bliss and Kauers gives $H_r(n,n)$ as the sum of the complementary minors of $M_{ij}=\binom{i+j}{i}$ obtained by deleting any $r$ rows and $r$ columns. They use increasing order on both index sets. To see a positive factorization, let $P_{ki}=\binom{k}{i}$ with zero outside its support, and $J_{ii}=(-1)^i$ diagonal. Then $M=PP^\mathsf{T}$, $\det M=1$, and binomial inversion gives $P^{-1}=JPJ$. Hence $M^{-1}=JP^\mathsf{T}PJ$. Jacobi's complementary-minor identity cancels the two diagonal sign factors. The transpose from complementary indices has no effect since $M$ is symmetric. Cauchy–Binet and summation of the two independent endpoint choices now give
$$
H_r(n,n)=\sum_{0\le k_1<\cdots<k_r\le N}
  \left(\sum_{0\le i_1<\cdots<i_r\le N}
        \det\left[\binom{k_a}{i_b}\right]_{a,b=1}^r\right)^2.
\tag{1}
$$

Set $f_t(i)=2^{-t}\binom ti$ on $\mathbb Z$, extended by zero, and let $\mathcal D(v_1,\ldots,v_r)$ be the sum over $i_1<\cdots<i_r$ of $\det[v_a(i_b)]$. Its absolute value is at most $r!\prod_a\|v_a\|_1$ by the determinant expansion. For the rows of (1) the sum may run over all integers. The normalized inner sum is $S=\mathcal D(f_{k_1},\ldots,f_{k_r})$. Define $d_a=N-k_a$ (thus $d_1>\cdots>d_r\ge0$), $D=d_1$, $M_0=N-D$, and $h_a=D-d_a$. Equation (1) divided by $4^{rN}$ becomes $\sum_d4^{-\sum_a d_a}S^2$.

### Confluent rows and a uniform bound

Write $Ev(i)=v(i-1)$, $T=(I+E)/2$ and $L=T-I$. Thus $f_{k_a}=T^{h_a}f_{M_0}$. For fixed $j\ge0$,
$$
\|L^jf_t\|_1\le\binom{t+j}{j}^{-1/2}.
\tag{2}
$$
Indeed, take $t+j$ independent fair signs, identify a positive sign with a Bernoulli success, and let $B$ be the total number of successes. The coefficient at $i$ of $L^jf_t$ is the expectation of the product of the last $j$ signs times $\mathbf1_{\{B=i\}}$, as is seen by multiplying generating polynomials. Exchangeability allows the product to be replaced by its average over all $j$-subsets. The distinct subset products are orthogonal in $L^2$, so the average has squared norm $1/\binom{t+j}{j}$. Summing absolute values over $i$ and applying Cauchy–Schwarz proves (2).

The discrete Taylor formula for the contraction $T$ gives
$$
T^h f_t=\sum_{j=0}^{r-1}\binom hjL^jf_t+R_{h,t},\qquad
\|R_{h,t}\|_1\le\binom hr\|L^rf_t\|_1.
\tag{3}
$$
For $h\ge r$ the remainder is $\sum_{s=0}^{h-r}\binom{h-1-s}{r-1} T^s L^r f_t$, by iterated telescoping; for $h<r$ it is zero. Inserting (3) into $\mathcal D$, any repeated unremaindered derivative order gives two proportional rows. Therefore the terms with no remainder contribute exactly
$$
\frac{\Delta(h)}{\prod_{j=0}^{r-1}j!}\,B_r(t),\qquad
B_r(t)=\mathcal D(f_t,Lf_t,\ldots,L^{r-1}f_t),
\qquad \Delta(h)=\prod_{a<b}(h_b-h_a).
$$
For a term with $\ell\ge1$ remainders, assign order $r$ to each of them. The total order is at least $r\ell+\binom{r-\ell}{2}=m+\ell(\ell+1)/2$. By (2), (3), multilinearity and the $\ell^1$ determinant bound, with $t=M_0$ and $0\le h_a\le D$ we have
$$
S=\frac{\Delta(h)}{\prod_{j=0}^{r-1}j!}\,B_r(t)
+O_r\!\left((1+D)^{r^2}(1+t)^{-(m+1)/2}\right).
\tag{4}
$$

### The leading determinant

The triangular binomial substitution $T^j=(I+L)^j$ has diagonal one. Thus $B_r(t)=\mathcal D(f_t,f_{t+1},\ldots,f_{t+r-1})$. Put $U=t+r-1$ and let $x^{\underline j}$ denote the falling factorial. For $0\le i\le U$,
$$
f_{U-j}(i)=f_U(i)\frac{2^j(U-i)^{\underline j}}{U^{\underline j}}\quad(0\le j<r).
$$
In row order $j=r-1,\ldots,0$ the determinant of the monic-in-$(U-i)$ falling factorials is $\Delta(i)$: reversing rows and replacing $i$ by $U-i$ have the same sign $(-1)^m$. For independent $X_a\sim\mathrm{Bin}(U,1/2)$ the resulting exact identity is
$$
B_r(t)=\frac{2^m}{r!\prod_{j=0}^{r-1}U^{\underline j}}\,
       {\mathbb E}|\Delta(X)|.
\tag{5}
$$
Ties vanish and each ordering of distinct endpoints contributes equally. Center and scale $X_a$ by $U/2$ and $\sqrt U/2$. The scaled variables converge jointly to independent standard normals $Z_a$. The expectations of the absolute Vandermondes converge too: the scaled binomial variables have moment generating functions bounded by $\exp(s^2/2)$ for all real $s$, by $\cosh(s/\sqrt U)^U\le\exp(s^2/2)$. This gives uniform integrability for every fixed polynomial degree. Thus
$$
t^{m/2} B_r(t)\longrightarrow G_r/r!,
\qquad
G_r={\mathbb E}|\Delta(Z)|=
\prod_{j=1}^r\frac{\Gamma(1+j/2)}{\Gamma(3/2)}.
\tag{6}
$$
The last equality is the classical Gaussian Mehta integral with Vandermonde power one, normalized by the mass $(2\pi)^{r/2}$ of the uncoupled Gaussian. [Macdonald–Mehta integral, Theorem 4.1](https://math.mit.edu/~etingof/18.735notes.pdf)

For each fixed $d$, (4)–(6) give $N^{m/2}S\to \Delta(h)G_r/(r!\prod j!)$. On $D\le N/2$ they also bound $N^{m/2}|S|$ by $O_r((1+D)^{r^2})$, summable after squaring and weighting by $4^{-\sum d_a}$. On $D>N/2$ the original determinant bound $|S|\le r!$ suffices: the weighted tail times $N^m$ tends to zero, since there are at most $(N+1)^r$ tuples and each weight is at most $4^{-N/2}$. Dominated convergence in (1) leaves
$$
\lim_{N\to\infty}N^m4^{-rN} H_r(N+2,N+2)=
\left(\frac{G_r}{r!\prod_{j=0}^{r-1}j!}\right)^2
\sum_{0\le e_1<\cdots<e_r}4^{-\sum e_a}\Delta(e)^2.
\tag{7}
$$
Here $(e_a)$ is the increasing reordering of the deficits, with $\Delta(e)^2=\Delta(h)^2$.

### Evaluating the geometric moment determinant

For $0<c<1$ let $K_{ij}=\sum_{e\ge0} c^e\binom ei\binom ej$, $0\le i,j<r$. Cauchy–Binet on finite truncations and passage to the limit show $\det K=\sum_{e_1<\cdots<e_r} c^{\sum e_a}\Delta(e)^2/(\prod_{j=0}^{r-1}j!)^2$. This is the geometric-weight Meixner normalization. It can be evaluated directly. The full bivariate generating series of these moments is
$$
\frac{1}{1-c(1+x)(1+y)}
=\frac{1}{1-c}\sum_{j\ge0}
 \left(\frac{c}{(1-c)^2}\right)^j
 \frac{x^j}{(1-vx)^{j+1}}\frac{y^j}{(1-vy)^{j+1}},
\qquad v=\frac c{1-c}.
$$
The coefficient matrix of the functions $x^j/(1-vx)^{j+1}$ is unit lower triangular on every leading square truncation. Taking determinants gives $\det K=c^m/(1-c)^{r^2}$. Apply (7) with $c=1/4$. Replacing $N=n-2$ contributes $4^{-2r}$, and $G_r/r!=\prod_{j=1}^r\Gamma(j/2)/\sqrt\pi$ by the gamma recurrence. This gives the stated constant.
