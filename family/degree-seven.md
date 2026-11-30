# The exact threshold in Boyd’s degree-seven floor recurrence

For positive integers $a$, set $u_0=a$, $u_1=a^2+1$ and $u_{n+2}=\lfloor u_{n+1}^2/u_n\rfloor$. Boyd proposed equation (13) for this sequence for all sufficiently large $a$. It concerns specialization to a finite integer $a$ uniformly over all indices $n$. [Original chapter, p. 338](https://doi.org/10.1093/oso/9780198536680.003.0025) · [Annotated text, p. 7](https://www.researchgate.net/publication/262181133_Linear_recurrence_relations_for_some_generalized_Pisot_sequences_-_annotated_with_corrections_and_additions)

**Theorem.** The generating function is $F(x)/D(x)$ exactly for the positive integers $a\ge4$, where
$$F=a+x-x^3-x^4-x^5-x^6,\qquad D=1-xF.$$
For every such parameter the minimal order of an eventual homogeneous linear recurrence over the rationals is seven.

## A recurrence with nonnegative weights

Fix $a\ge4$. Since $D(0)=1$ and $D(1/a)<0$, choose a zero $y\in(0,1/a)$ and put $q=1/y$. Indeed, at $x=1/a\le1/4$ the four positive monomials $x^4+x^5+x^6+x^7$ sum to less than $x^2$. The equation at the root gives $a=q-y+y^3+y^4+y^5+y^6$. Write $D=(1-qx)R$, where $R=\sum_{j=0}^6 r_jx^j$. Multiplication gives
$$
(r_0,\ldots,r_6)=
(1,\ y-y^3-y^4-y^5-y^6,\ -y^2-y^3-y^4-y^5,\
-y-y^2-y^3-y^4,\ -y-y^2-y^3,\ -y-y^2,\ -y).
$$

Write $1/R=\sum_{n\ge0}w_nx^n$ and $L=\sum_{n=0}^7w_nx^n$. Put $B=1-RL$. Its coefficients vanish in degrees zero through seven. The coefficient at degree eight equals $w_8$. In degrees 9 through 13 every contribution to $[x^j]RL$ is $r_iw_{j-i}$ with $2\le i\le6$ and $3\le j-i\le7$. Each such $r_i$ is negative. The finite inequalities below imply $w_3,\ldots,w_8>0$. Thus $B$ has positive coefficients in degrees 8 through 13 and no others. Their sum is at most one since
$$1-B(1)=R(1)L(1)=\frac{4-a}{1-q}L(1)\ge0.$$
Here $L(1)>0$ follows from $1+w_1>0$ and $w_2,\ldots,w_7>0$. Equality of the weight sum to one is allowed at $a=4$.

We have $(1-B)\sum w_nx^n=L$. Beyond degree seven the $w_n$ therefore obey the homogeneous recurrence with these nonnegative weights, with missing negative subscripts set to zero. Define
$$d_n=q w_{n+2}-w_{n+3}.$$
For $n\ge18$ the $d_n$ obey the same recurrence, obtained by applying it to each of their two summands.

## Finite inequalities

For every real $0<y<1/4$ the polynomial recurrence for $w_j$ gives
$$
1+w_1>0,\qquad 0<w_j<1/2\quad(2\le j\le14),\qquad
0<d_j<7/8\quad(5\le j\le17).
$$
The accompanying [integer certificate](check.py) proves these finite inequalities by substitution. Specifically $w_0=1$, $w_n=-\sum_{j=1}^{\min(6,n)} r_jw_{n-j}$, and the $w_j$ for $j>0$ have zero constant coefficient as polynomials in $y$, so the definition of $d_j$ gives an integer polynomial. For each requested positive polynomial $P(y)=\sum c_i y^i$ of degree at most $m$, substitute $y=z/[4(1+z)]$. The coefficients after multiplying by $4^m(1+z)^m$ are
$$\sum_{i=0}^k c_i4^{m-i}\binom{m-i}{k-i},\qquad 0\le k\le m.$$
The certificate checks that every coefficient is nonnegative and at least one is positive. Since $z>0$ ranges over the positive reals, this establishes the strict inequalities. All operations use integers.

Induction using the lags 8 through 13 propagates $0<w_j<1/2$ to every $j\ge2$ (start at $j=15$). The same induction propagates $0<d_j<7/8$ to every $j\ge5$ (start at $j=18$).

## Returning to the floor recurrence

Let $h_n=[x^n](1/D)$ and $c_n=h_{n+1}$. These are integers and $\sum c_nx^n=F/D$. The identity $(1-qx)/D=1/R$ yields $c_{n+1}-q c_n=w_{n+2}>0$, so $c_n\ge a$ for all $n$, with $c_0=a$ and $c_1=a^2+1$. Then
$$\frac{c_{n+1}^2}{c_n}-c_{n+2}=d_n+\frac{w_{n+2}^2}{c_n}.$$
For $n\ge5$ the right side is strictly between zero and $7/8+1/16<1$. For $n=0,\ldots,4$, the certificate sets $a=t+4$ and directly computes the polynomials $c_{n+1}^2-c_nc_{n+2}$ and $c_n-(c_{n+1}^2-c_nc_{n+2})$ from $D\sum h_nx^n=1$. Both have nonnegative coefficients and strictly positive constant term. This gives both floor inequalities at every nonnegative index and proves $c_n=u_n$ by induction.

For $a=1$ the proposed term at index 2 is 3 and the floor term is 4. For $a=2,3$ the first disagreement is at index 6. The respective predicted terms are 345 and 3765, while the actual terms are 346 and 3766. This proves sharpness. Finally $D+xF=1$ gives $\gcd(D,F)=1$. Any eventual rational homogeneous recurrence makes its denominator times $F/D$ a polynomial, so its denominator must be divisible by the degree-seven $D$.
