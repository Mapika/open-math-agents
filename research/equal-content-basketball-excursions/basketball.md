# A recurrence for equal-content basketball excursions

Manuel Kauers and Christoph Koutschan's Conjecture 15 asks for a recurrence for the number of words on $1,2,3,4,5$ with each letter occurring $n$ times, such that the sum of every prefix of length $j$ is at most $3j$. We prove their recurrence for every $n\ge0$. The proof gives an explicit coefficient formula and a rational certificate whose verification uses only polynomial arithmetic. [Original paper, §6.1](https://cs.uwaterloo.ca/journals/JIS/VOL26/Koutschan/kout4.pdf) · [A215570](https://oeis.org/A215570) · [Registered statement](https://github.com/lefttosolve2/open-math-agents/pull/64589)

The [ProveIt manuscript prepared for Vladimir Reshetnikov](https://github.com/VladimirReshetnikov/ProveIt/commit/c58206ca101d4744a015a0f0104646109357d943) proved Conjecture 15 in October 2026 by a Legendre coefficient formula and rational telescoping. That project also derives Kotěšovec’s asymptotic and higher corrections. We located it after deriving our argument. Our contribution here is an independently developed, complete Lean proof of the previously resolved recurrence from the literal prefix-constrained word count.

## The equal-content formula

Replace each letter $i$ by the step $3-i$. The partial-sum condition means that the walk stays nonnegative. Deleting the $n$ zero steps leaves an excursion with $n$ occurrences of each of the four steps $+1,+2,-1,-2$. There are exactly $\binom{5n}{n}$ ways to reinsert the zero steps, including when $n=0$. The kernel method for basketball excursions counted by length appears in Banderier, Krattenthaler, Krinik, Kruchinin, Kruchinin, Nguyen and Wallner, Proposition 3.7. We retain four independent markers to extract the prescribed content. [Basketball walks](https://www.mat.univie.ac.at/~kratt/artikel/basket.pdf)

Give the four steps weights $a,b,c,d$ in the order above, and let $t$ mark walk length. Define
$$
 \Phi(v)=1+bdv^2+\frac{v^2(a+bcv)(c+dav)}{(1-bdv^2)^2},\quad
 v=t\Phi(v),\quad E=\Phi(v).
$$
These equations uniquely specify formal power series with $v(0)=0$. Put
$$
 P=\frac{v(a+bcv)}{1-bdv^2},\qquad R=\frac{v(c+dav)}{1-bdv^2}.
$$
Then $P=av+bvR$, $R=cv+dvP$, and $E=1+PR+bdv^2$. Multiplication gives the Laurent-polynomial factorization
$$
 E(1-t(au+bu^2+c/u+d/u^2))
   =(1-Pu-bvu^2)(1-R/u-dv/u^2).
$$
To see directly what it counts, set $F(u)=E/(1-Pu-bvu^2)$. Its height-zero and height-one coefficients are $E$ and $EP$. The factorization gives
$$
 (1-t(au+bu^2+c/u+d/u^2))F
 =1-t(cE+dEP)/u-tdE/u^2.
$$
This is the append-one-step recurrence for all walks starting at zero and staying nonnegative. The two subtracted terms remove exactly the transitions to negative heights. At each length the recurrence determines every coefficient from the preceding length, starting with the empty walk. Thus the constant coefficient in $u$, namely $E$, counts excursions.

By Lagrange inversion, $[t^{4n}]E=[v^{4n}]\Phi(v)^{4n+1}/(4n+1)$. In extracting $a^nb^nc^nd^n$, every occurrence of the fractional term in $\Phi$ contributes exactly two letters from $\{a,c\}$. There must therefore be $n$ such occurrences. In $(a+bcv)^n(c+dav)^n$ the numbers $j$ of $bcv$ and $dav$ choices must coincide, giving $\binom nj^2(bdv^2)^j$ after removing $a^nc^n$. All remaining weights occur as $bdv^2$. This gives the original count
$$
 a_n=\binom{5n}{n}\frac{\binom{4n+1}{n}}{4n+1}
 [z^n]\frac{(1+z)^{3n+1}}{(1-z)^{2n}}
 \sum_{j=0}^n\binom nj^2 z^j. \tag{1}
$$
Here $a_n$ denotes the word count, distinct from the marker $a$. The first values are $1,35,18720$.

## A residue of a Legendre polynomial

Write $P_n(x)$ for the Legendre polynomial, normalized by $P_n(1)=1$. Its binomial expansion gives
$$
 \sum_{j=0}^n\binom nj^2z^j=(1-z)^n P_n((1+z)/(1-z)).
$$
This follows directly by applying the product rule to Rodrigues' formula $P_n(x)=(2^nn!)^{-1}(d/dx)^n((x-1)^n(x+1)^n)$. Substitute $z=(x-1)/(x+1)$ in the coefficient residue at $z=0$ in (1). Put $D=x^2-1$, $W_n=x^{3n+1}/((x+1)D^{n+1})$, and let $h_n=n!^3(n+1)!^2a_n/(5n)!$ be the normalization of Conjecture 15. The change of variable and the factorials in (1) give
$$
 h_n=k_n\operatorname{Res}_{x=1} W_n P_n(x)\,dx,\qquad
 k_n=4^{n+1}\frac{n!(n+1)!^2}{(3n+1)!}. \tag{2}
$$
For example at $n=0$ the residue equals $1/4$. All residues are coefficients in formal Laurent expansions at $x=1$.

Let $C_0,C_1,C_2,C_3$ be the four signed coefficient polynomials in Conjecture 15, in ascending order of shift. They appear in full in [certificate.py](certificate.py). Put $U=P_n$, $V=P_{n-1}$, with $P_{-1}=1$ at the endpoint. The Legendre relations give
$$
 DU'=n(xU-V),\qquad DV'=n(U-xV),\qquad
 (n+i+1)P_{n+i+1}=(2n+2i+1)xP_{n+i}-(n+i)P_{n+i-1}.
$$
They remain valid at $n=0$ under this convention. Express the following polynomial as $T_1U+T_2V$ by that last recurrence:
$$
 \sum_{i=0}^3 C_i(n)\frac{k_{n+i}}{k_n}x^{3i}D^{3-i}P_{n+i}.
$$
We certify two polynomials $A,B\in\mathbb Q(n)[x]$ of degrees 10 and 9 satisfying
$$
 \frac{W_n}{D^3}(T_1U+T_2V)=
 \frac{d}{dx}\left(\frac{xW_n}{D^2}(AU+BV)\right). \tag{3}
$$
For reproducibility, set $J=(3n+2)D-x(x-1)-2(n+3)x^2$. Multiplying the right side of (3) by $D^3/W_n$ gives the pair
$$
 L(A,B)=\big(xDA'+JA+nx(xA+B),\;xDB'+JB-nx(A+xB)\big).
$$
Start with $A=B=0$. For $j=0,\ldots,10$, add to their respective $x^j$ coefficients the degree-$j$ coefficients of $(T_1,T_2)-L(A,B)$ divided by $-(3n+2+j)$. The certificate computes these eleven steps over the rational function field and checks both polynomial identities **in every degree**, including the final two coefficients beyond the elimination range. The only variable denominators introduced are $3n+2+j$, the positive factors in $k_{n+i}/k_n$, and positive Legendre indices $n+i+1$. Thus specialization is valid for every $n\ge0$.

The residue of a derivative of a Laurent series is zero. Equations (2) and (3) give $\sum_{i=0}^3 C_i(n)h_{n+i}=0$, as claimed. Multiplying back by the factorial factor in (2) gives the unnormalized recurrence in the registration. The executable certificate checks a polynomial identity for arbitrary $n$. Separately, [check_counts.py](check_counts.py) compares (1) with direct nonnegative-walk counts through $n=10$ and all 51 entries of the [source table](https://oeis.org/A215570/b215570.txt).
