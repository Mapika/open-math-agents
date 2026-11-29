# Necessary conditions for linear recurrence in three of Kimberling’s harmonic block sequences

For each of the shifts $c=5,6,7$, take $a_1=1$. Choose the least $a_2$ for which $H_{a_2+c}-H_{a_1+c}>1$. At each subsequent step choose the least next endpoint for which the harmonic block sum strictly exceeds the preceding block sum. Here $H_m=\sum_{j=1}^m1/j$. These are Clark Kimberling’s A225920, A225921 and A225922, respectively. The second terms are 13, 14 and 16. For the last sequence the OEIS example contains a conflicting 15; the strict harmonic inequality, published term list and registered statement give 16. [A225920](https://oeis.org/A225920) · [A225921](https://oeis.org/A225921) · [A225922](https://oeis.org/A225922)

**Theorem.** Each sequence has a ratio limit $L$ and a constant $C>0$ with $a_n=CL^n+O(1)$. If it satisfies a homogeneous constant-coefficient rational recurrence on any infinite tail, then $L$ is a Pisot number of algebraic degree greater than 100. In particular every such recurrence must have order greater than 100. The three limits are approximately 2.91222881, 2.77213193 and 2.80628750.

The companion [Schur certificate](pisot.md) addresses the remaining Pisot alternative. Kimberling’s [earlier two-endpoint formulation](https://oeis.org/A224820) records convergence of the block sums and endpoint ratios and asks which endpoint pairs lead to a linear recurrence. Max Alekseyev reported an order-below-50 test and a shifted quadratic estimate in 2022. An obstruction from a finite prefix alone can disappear after a change of starting index. Our calculation excludes bounded-order recurrences on *every* tail and excludes a Salem dominant root without an order bound. David Boyd developed the Pisot–Salem alternative and the almost-periodic backward-extension test for nearest-integer Pisot sequences. We adapt his method to the strict harmonic-sum rule and its one-sided error. [Kimberling and Alekseyev](https://oeis.org/A225918) · [Boyd, §§4–5](https://www.numdam.org/item/AST_1979__61__35_0.pdf) · [Ekhad, Sloane and Zeilberger](https://arxiv.org/abs/1609.05570)

## The growth constant

Put $u_n=a_n+c$ and $b_n=H_{u_{n+1}}-H_{u_n}$. The sums exceed 1 and strictly increase. Minimality gives $0<b_{n+1}-b_n\le1/u_{n+2}$. Integration of $1/x$ gives
$$
 \log((v+1)/(u+1))\le H_v-H_u\le\log(v/u)
$$
for successive endpoints $u,v$, so $v>2u$. The remaining increments sum to at most $1/v$. Thus $b_n$ has a limit, and its exponential $L$ obeys
$$
 (v+1)/(u+1)\le L\le(v/u)e^{1/v}\le(v+2)/u .
$$
The last inequality uses $v\ge2$ and $e^{1/v}\le1/(1-1/v)$. The interval proves the ratio limit and supplies certified precision at an arbitrary index. In the three cases it gives $2.7<L<3$. Put $s_n=u_n+1/2$. Then $|s_{n+1}-Ls_n|\le3$, since $-2\le v-Lu\le L-1$. Summing the increments of $s_n/L^n$ shows that it converges to a constant $C$, with $|s_n-CL^n|\le3/(L-1)$. Since $s_n$ is positive and unbounded, $C>0$.

## Exact endpoint comparisons

For $m\ge1$, write $H_m=\gamma+\log(m+1/2)+r_m$. Then $|r_m|\le1/m^2$. Indeed $\log((j+1/2)/(j-1/2))-1/j$ is positive and at most $1/(3j^3)$, by the series for the inverse hyperbolic tangent. Sum from $j=m+1$ to infinity and use $r_j\to0$. For $u<v\le w$ the centered logarithm for $H_w-2H_v+H_u$ therefore has error at most $4/u^2$. With $p=(2w+1)(2u+1)$ and $q=(2v+1)^2$, the logarithm has sign $p-q$ and absolute value at least $|p-q|/\max(p,q)$. [blocks.py](blocks.py) checks this integer inequality at the candidate endpoint and its predecessor. It uses exact rational harmonic sums for inconclusive small comparisons.

Let $x=s_n,y=s_{n+1},z=s_{n+2}$, and $u=x-1/2$. The two endpoint tests yield
$$
 (y^2/x)e^{-4/u^2}\le z\le 1+(y^2/x)e^{4/u^2}.
$$
For $u\ge1000$, $y^2/x\le 16u$ by the ratio interval. Consequently $-64/u\le z-y^2/x\le1+128/u$. The identity
$$
 D_n=s_{n+2}-2Ls_{n+1}+L^2s_n=z-y^2/x+(y-Lx)^2/x
$$
places $D_n$ between $-64/u$ and $1+137/u$. Its distance from $[0,1]$ tends to zero. In all three sequences $-1/4\le D_n\le5/4$ for every $n\ge1$. For the small endpoints [salem.py](salem.py) checks the first 16 instances with exact rational intervals, and the sixteenth endpoint already exceeds 1000.

## The algebraic alternatives

Suppose a rational recurrence of order $d$ holds from any index on. Consider all vectors of $d$ consecutive terms on that tail. Their integer span is a free abelian subgroup of $\mathbb Z^d$ of rank at most $d$. The rational shift matrix preserves the subgroup. On its rational span the shift therefore has a monic integral characteristic polynomial of degree at most $d$. On each generating vector its iterates are $O(L^n)$, so every eigenvalue has modulus at most $L$. Cayley–Hamilton supplies a recurrence for the original tail. Dividing by $a_n$ and taking the ratio limit shows that $L$ is a root. In particular its minimal polynomial is monic integral of degree at most $d$ and its coefficient absolute sum is at most $(1+L)^d<5^d$.

After deleting a finite prefix, a rational recurrent sequence has an exponential polynomial expansion. Equivalently, its generating function is rational, and its nonzero characteristic roots are the reciprocal poles in lowest terms. The bound $a_n=CL^n+O(1)$ leaves just one pole in the open unit disk, simple at $1/L$, and makes all poles on the unit circle simple. For the last assertion the bounded remainder has radial bound $O(1/(1-r))$ on $|z|=r<1$. Rationality over $\mathbb Q$ makes each set of reciprocal poles stable under conjugacy. Thus all conjugates other than $L$ have modulus at most one. If they all have modulus strictly below one, $L$ is Pisot. Otherwise an irreducible integral polynomial for $L$ shares a zero with its reciprocal polynomial because complex conjugation on the unit circle agrees with inversion. It is reciprocal up to sign. Its roots off the circle are exactly $L,L^{-1}$, and its constant is a unit. This is the Salem alternative.

## Excluding the Salem alternative

Every other irreducible factor of the minimal nonzero characteristic polynomial has roots of modulus at most one. Its nonzero integral constant term then forces every root in that factor to have modulus one. After shifting to the centered sequence, the full tail expansion consequently has the form
$$
 t_n=CL^n+BL^{-n}+T_n,
$$
where $T_n$ is a finite sum of powers of numbers of modulus one, including a possible constant. The two-sided extension takes values in $\tfrac12+\mathbb Z$ for every integer $n$. To see this, first extend the *integer* sequence using its monic integral recurrence with constant term a unit, and only then add $c+1/2$. The recurrence exists by taking the minimal nonzero factors just described.

Apply the same difference operator as for $D_n$ to obtain $D^t_n=YL^{-n}+V_n$, where $Y=B(L^{-1}-L)^2$ and $V_n$ is a finite sum of unit exponentials. For each fixed integer $n$ there are arbitrarily large positive translates along which all of the finitely many unit phases return arbitrarily close to their original values. This follows from compactness of their product torus (simultaneous Dirichlet approximation also suffices). The tail agrees with $s_n$, so its asymptotic bounds give $0\le V_n\le1$ on the entire two-sided orbit.

Equality $t_n=s_n$ propagates backwards to index 1. If the next three terms agree, then $D^t_{n+1}=D_{n+1}$ and $|YL^{-n}|\le5L/4$. Hence
$$
 L^2|t_n-s_n|=|YL^{-n}+V_n-D_n|\le 5(L+1)/4<L^2.
$$
The difference of the two half-integers is integral, forcing equality.

For $1\le n\le16$, intersect the intervals $Y\in L^n[D_n-1,D_n]$. At each preceding index the two known later terms give the necessary condition
$$
 L^2t_n\in YL^{-n}+[0,1]+2Lt_{n+1}-t_{n+2}.
$$
After a unique half-integer survives, intersect the bound on $Y$ once more. For shift five the only candidates are $t_0=5/2$ and $t_{-1}=3/2$; the next interval admits no half-integer. For shifts six and seven the interval already excludes every half-integer at zero. [salem.py](salem.py) implements the intersections with outward rational interval arithmetic. This eliminates the Salem alternative in every degree.

## Excluding small degree on every tail

Set $d=100$, $b=25000$. The verifier encloses $L$ by the original harmonic construction until it can certify every integer $h_i=\lfloor 2^b L^i\rfloor$ for $0\le i\le d$. Consider the lattice generated by $(e_i,h_i)$ in $\mathbb Z^{d+2}$, where $e_i$ denotes the corresponding unit vector in the first $d+1$ coordinates. If the minimal polynomial had degree at most $d$, its padded coefficient vector $p$ would give a nonzero lattice vector $(p,\sum p_i h_i)$. Both $\|p\|_2$ and $|\sum p_i h_i|$ are at most $\|p\|_1<5^d$, since $\sum p_iL^i=0$.

[lattice.py](lattice.py) certifies that every nonzero lattice vector has squared length greater than $2\cdot25^d$. It uses LLL to find a basis and verifies the integer change of basis has determinant of absolute value one. Fraction-free elimination checks that every ratio of consecutive leading Gram determinants exceeds the stated bound. These ratios are the squared Gram–Schmidt lengths. The last nonzero coordinate of any lattice vector in this ordered basis contributes at least the corresponding Gram–Schmidt length to its norm. This certificate uses no assumption about floating-point accuracy of the basis finder. The witnesses enclose the growth constants using 16,435, 17,229 and 17,024 original terms, respectively. The test consequently constrains the growth constant of the entire sequence, independently of any proposed starting index.

Run the following with Python and python-flint 0.8.0. The backward check uses only the Python standard library.

```sh
python3 salem.py
python3 lattice.py 5 100 25000
python3 lattice.py 6 100 25000
python3 lattice.py 7 100 25000
```
