# Excluding all Pisot growth constants for the three harmonic sequences

For each of Kimberling’s sequences [A225920](https://oeis.org/A225920), [A225921](https://oeis.org/A225921), and [A225922](https://oeis.org/A225922), the limiting ratio $L$ is **not a Pisot number**. Together with the [harmonic block and Salem argument](harmonic.md), this proves that none of the three sequences satisfies a homogeneous linear recurrence with constant rational coefficients, even if the recurrence is allowed to start at an arbitrary index.

The test is a Schur coefficient search in the tradition of Dufresnoy–Pisot and David W. Boyd. Boyd gave an algorithm to locate every Pisot number in suitable real intervals and used it to rule out rational recurrences for particular nearest-integer Pisot sequences. Here the ratio intervals come from Kimberling’s strictly increasing *harmonic sums*, and we give all data and arithmetic for these three intervals. [Boyd, *Pisot and Salem numbers in intervals of the real line* (1978)](https://doi.org/10.2307/2006349) · [Boyd, *Pisot sequences, Pisot numbers and Salem numbers* (1979), §§4–5](https://www.numdam.org/item/AST_1979__61__35_0.pdf)

## The integer Taylor coefficients

Suppose $L$ is a Pisot number and $P(z)$ is its monic irreducible polynomial of degree $d$. Since $2.7<L<3$, it is not an integer. Put $P^*(z)=z^dP(1/z)$. No root has modulus one. If $P$ and $P^*$ share a root, irreducibility forces all roots to occur in reciprocal pairs. Only $L$ is outside the unit disk, so $d=2$, and $L+1/L$ would be an integer. The bounds put this sum strictly between 3 and 4. Thus $P/P^*$ is nonconstant and its sole pole inside the unit disk is $1/L$.

Choose the sign in $U(z)=\pm P(z)/P^*(z)$ making $U(0)>0$. Its Taylor coefficients $u_j$ are integers since $P^*(0)=1$. Write

$$
 f(z)=\frac{1-Lz}{L-z}U(z)=\sum_{j\ge0}c_jz^j .
$$

The simple zero at $1/L$ cancels the pole, and both factors have modulus one on the unit circle. Thus $f$ is holomorphic throughout a neighborhood of the closed disk with $|f|\le1$ inside. All its Taylor coefficients are real. With $u_{-1}=c_{-1}=0$,

$$
 c_j=(u_j-Lu_{j-1}+c_{j-1})/L.
$$

In particular $u_0\in\{1,2\}$.

## Successive Schur parameters

Set $f_0=f$. For a Schur function $f_j$, let $g_j=f_j(0)\in[-1,1]$. If $|g_j|<1$, Schwarz’s lemma applied to $(f_j-g_j)/(1-g_jf_j)$ shows that

$$
 f_{j+1}(z)=\frac{f_j(z)-g_j}{z(1-g_jf_j(z))}
$$

is again a Schur function. The inverse substitution is $w\mapsto (g_j+zw)/(1+g_jzw)$.

For $n\ge1$ successive nonterminal parameters $g_0,\ldots,g_{n-1}$, the product of these inverse substitutions is represented by the matrix

$$
 M_n(z)=
 \begin{pmatrix}zB^{\mathrm{rev}}& A\\ zA^{\mathrm{rev}}&B\end{pmatrix},
 \qquad \det M_n=z^n K,\quad K=\prod_{j<n}(1-g_j^2).
$$

Here $A,B$ are coefficient lists of length $n$, with reversal taken including any trailing zero, and $B(0)=1$. Indeed the single factor is the matrix with rows $(z,g_j)$, $(g_jz,1)$. Multiplication by the next factor sends $A$ to $A+g_nzB^{\mathrm{rev}}$ and $B$ to $B+g_nzA^{\mathrm{rev}}$. In particular, subtraction of $A/B$ from $M_n(f_n)$ gives

$$
 f-\frac AB=\frac{z^nK f_n}{B(B+zA^{\mathrm{rev}} f_n)}.
$$

The first $n$ coefficients of $A/B$ are $c_0,\ldots,c_{n-1}$. The next coefficient is $m=-\sum_{j=1}^{n-1} B_j c_{n-j}$, as $\deg A,\deg B<n$. Therefore $c_n=m+Kg_n$. For the empty prefix take $m=0,K=1$.

Every possible next integer $u_n$ must thus lie in the closed interval

$$
 L(u_{n-1}+m)-c_{n-1}+LK[-1,1].
$$

We try every such integer. If $u_0=1$ and $u_1=0$ then $f(0)=1/L$ and $f'(0)=L^{-2}-1$. Equality in Schwarz’s lemma makes $f_1$ identically $-1$. Hence $f=(1-Lz)/(L-z)$ and $U=1$, which was already excluded. This is the only terminal branch removed analytically; the verifier requires every remaining candidate retained for descent to have its parameter strictly between $-1$ and $1$.

## Finite exhaustive certificate

[schur.py](schur.py) encloses $L$ using the [original least harmonic endpoints](blocks.py) and propagates outward-rounded Arb balls with 512 bits of working precision. The lower bound for the first integer tried uses the ceiling of a downward endpoint, and the upper bound for the last integer uses the floor of an upward endpoint. A failed strict comparison at a potential terminal branch stops the calculation unless the parameter interval is already disjoint from $[-1,1]$. For each shift the complete search ends with an empty level, excluding the hypothesized Pisot number. The first empty levels and total numbers of visited prefixes (including the empty prefix) are

| Shift | First empty level | Visited prefixes |
|---:|---:|---:|
| 5 | 61 | 209,506 |
| 6 | 53 | 60,583 |
| 7 | 56 | 77,274 |

There is no degree cutoff in this argument. Run **python3 schur.py 5 6 7** with Python and python-flint 0.8.0 to print all level populations.
