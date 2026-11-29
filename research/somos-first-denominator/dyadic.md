# Exact first failure in a positive proportion of odd Somos orders

Let $N(k)$ be the first nonintegral index of the standard Somos-$k$ sequence, with the first $k$ entries equal to one and indexed from zero. We prove Hanna’s predicted value $N(k)=2k$ on an explicit set of orders of lower natural density $5/128$ among all positive integers. In particular,
$$
N(2^{J+1}+1)=2(2^{J+1}+1)\qquad(J\ge4).
$$
Hernandez Juan gave a linear bound on the excess over $2k$ and checked the exact two choices through $k=8191$. Our starting point is his first-block recurrence; the modular profile calculation below identifies the first failure itself for unbounded orders. [Hanna's conjecture](https://oeis.org/A030127) · [Odd-index alternative](https://oeis.org/A101591) · [Juan, §2.1](https://hexagonmath.org/pdf/2611.00597v1).

## The binary rule

Take $k=2m+1$ with $m\ge16$ divisible by eight, and write $Q$ for the numerator in the original sum defining $a_{2k}$. Write $d\in\{4,5,6,7\}$ for the integer given by the **first three binary digits** of $m$. Let $b$ be the parity of the number of zeros in the remaining binary digits, including trailing zeros, without leading padding. Then $Q$ is congruent to the following number $R$ modulo $\gcd(m,16)$.

| $d$ | $b=0$ | $b=1$ |
|---|---:|---:|
| 4 | 8 | 12 |
| 5 | 12 | 8 |
| 6 | 4 | 0 |
| 7 | 0 | 4 |

The first block $a_k,\ldots,a_{2k-1}$ always consists of integers, and $a_{2k}=Q/m$. Hence any nonzero residue modulo $\gcd(m,16)$ forces $N(k)=2k$. The stated family of powers follows with $d=4$; the two columns give $8$ for even $J$ and $12$ for odd $J$ modulo 16.

## Reversing the first block

Write $A=m-1$, $c_t=a_{k+t}-1$ for $0\le t<k$, and $D=\gcd(m,16)\in\{8,16\}$. All polynomial identities in the algorithm may be computed modulo 16 and then projected modulo $D$: in the original recurrence $A\equiv-1\pmod D$. In particular, any appearance below of $-1$ in place of $A$ is legitimate modulo $D$, including when $m\equiv8\pmod{16}$.

Expanding the defining sum, as in Juan (2.2)–(2.5), gives
$$
c_t=A+\sum_{u<t}c_u+h_t,\qquad
h_t=0\ (t\le m),\qquad
h_{m+1+s}=\sum_{i=0}^{s}c_i c_{2s+1-i}\quad(0\le s<m).
$$
Thus $c_i=A2^i$ for $0\le i\le m$, and the first factors in the convolution can always be replaced by $-2^i$. Solving the prefix sum gives, with $h_t=0$ for negative $t$,
$$
c_t\equiv-2^t+\sum_{a=0}^{4} w_a h_{t-a}\pmod D,\qquad w=(1,1,2,4,8).
$$
Indeed the exact coefficient on $h_{t-a}$ is $2^{a-1}$ for $a\ge1$.

Define $f(j)=c_{k-j}$ for $1\le j\le m$, and set it to zero for $j>m$. Put $V(a)=(2,2,4,8)_a$ for $a=0,1,2,3$, zero at all other integers. The following single equation holds for every $j\ge1$:
$$
f(j)\equiv V(m-j)+\sum_{i=0}^8 B_i f(2j+i)\pmod D,\qquad
B=(15,14,11,6,10,4,4,8,8).
$$

For $j=m-s$, $0\le s\le7$, the convolution only uses original early entries since $2s+1\le15\le m$. Here $h_{m+1+s}\equiv(s+1)2^{2s+1}$, equal to 2 at $s=0$ and zero thereafter modulo $D$. This gives $V(s)$, and $2j>m$ throughout these seam positions for $m\ge16$. For $j\le m-8$, use the previous formula for $c_{k-j}$ and the convolution for each $h_{k-j-a}$. Its first four indices suffice, because $2^i\equiv0$ for $i\ge4$. The coefficients are those of
$$
-\left(\sum_{a=0}^4 w_a X^{2a}\right)(1+2X+4X^2+8X^3)\pmod{16},
$$
which is exactly the displayed $B$. Any $2j+i>m$ used in this calculation is at most $2m-8$, so its untruncated value $c_{k-(2j+i)}$ comes from an early index at least nine, giving zero modulo $D$. For $j>m$ both sides are zero by extension.

## The four profiles

A profile $v$ centered at $M$ contributes $v(M-j)$ at $j$, again extended by zero outside its four entries. Under the displayed sum with coefficients $B_i$ it becomes a profile centered at $\lfloor M/2\rfloor$, with entries
$$
(T_e v)(z)=\sum_{i=0}^8 B_i v(2z+e-i)\pmod {16},\qquad e=M\bmod2 .
$$
The whole orbit of $V$ is the following table:
   
| state | four entries | $T_0$ | $T_1$ |
|---|---|---:|---:|
| 0 | 2,2,4,8 | 1 | 2 |
| 1 | 14,14,12,8 | 0 | 3 |
| 2 | 10,2,12,8 | 3 | 2 |
| 3 | 6,14,4,8 | 2 | 3 |

These four finite identities require checking only $0\le z\le5$: below that range $2z+e<0$ and above it $2z+e-8>3$. Repeated substitution now expresses $f$ exactly as the sum of the profiles centered at $m,\lfloor m/2\rfloor,\lfloor m/4\rfloor,\ldots,1$, in the states obtained by consuming the binary digits of $m$ from the low end. Termination on $j\ge1$ follows because every argument $2j+i$ strictly exceeds $j$. The parity of the state starts at zero, flips on reading a zero digit and stays unchanged on a one.

## Summing the first numerator

With $1\le j\le m$ we have $Q=\sum_j(1+c_j)(1+f(j))$. Therefore
$$
Q\equiv -14+\sum_{j=1}^m f(j)-2 f(1)-4 f(2)-8 f(3)\pmod D .
$$
Here $m\equiv0$, and $2^j$ vanishes for $j\ge4$. Every four-entry profile has total zero modulo 16, so only centers less than four affect the unweighted sum. Only centers at most six affect $f(1),f(2),f(3)$. For any fixed leading three-bit value $d$, the last three centers are $d$, $a=\lfloor d/2\rfloor$ and $1$; all preceding centers are at least eight. If $v$ is the profile at $d$, put $w=T_{d\bmod2}v$, $u=T_{a\bmod2}w$. The needed $f(j)$ for $j=1,2,3$ equals $v(d-j)+w(a-j)+u(1-j)$, and the unweighted sum equals $\sum_{j=1}^a w(a-j)+u(0)$. Evaluating these four-entry arrays gives the table at the beginning, depending only on the parity of the state at $d$, namely $b$. The accompanying Python verifier evaluates every entry of both tables using integer arithmetic.

## Density

Select exactly the orders $k=2m+1$ for which the displayed residue is nonzero modulo $D$. Within each interval of fixed first three binary digits, consecutive pairs of the form $32u,32u+16$ switch the parity $b$, as do $32u+8,32u+24$. Ignore the bounded initial range in which bit 4 is a leading digit. The first pair always succeeds on leading bits 10 and succeeds once on leading bits 11; the second pair always succeeds once. Thus among all $m$ the selected fraction is $3/32$ on the first half of each dyadic interval and $1/16$ on the second, with bounded endpoint errors on each fixed-prefix interval. At the ends of complete dyadic intervals the density in $m$ tends to $5/64$; within an interval the first half has the higher rate. Consequently the lower natural density is $5/64$ for $m$ and $5/128$ for the corresponding $k$. Orders for which the residue vanishes may also satisfy $N(k)=2k$.
