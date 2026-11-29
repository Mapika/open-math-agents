# An order-seven recurrence for the four-letter equal-content ballot words

Let $a_n$ count the words with $n$ copies each of $1,2,3,4$ such that the sum of each prefix of length $j$ is at most $5j/2$. For every $n\ge0$,
$$
                 \sum_{i=0}^7 P_i(n)a_{n+i}=0.
$$
The eight integer polynomials are given in [recurrence.json](recurrence.json), with shifts $i=0,\ldots,7$ and coefficients in **ascending** powers of $n$. Each has degree 63. All coefficients of $P_7$ are positive, so the equation and the initial values $1,7,403,40350,5223915,783353872,129141898872$ determine the entire sequence. For example, `python3 evaluate.py 134` computes the first term beyond the published table using only Python's integer arithmetic. [Evaluator](evaluate.py)

This gives a scalar recurrence of the kind requested by Manuel Kauers and Christoph Koutschan for Alois P. Heinz's A215562. They reported that the 134 available terms did not yield a guessed recurrence. An October report in Vladimir Reshetnikov's ProveIt repository proves D-finiteness for all alphabet sizes and several asymptotics. Its section “Find and explain the fourth-row recurrence” identifies the explicit fourth-row operator as outstanding. Part IV of that report already proves the related five-letter recurrence. We make no minimality claim for order seven. [OEIS A215562](https://oeis.org/A215562) · [Kauers–Koutschan, §6.1](https://cs.uwaterloo.ca/journals/JIS/VOL26/Koutschan/kout4.pdf) · [Earlier all-rows report](https://github.com/VladimirReshetnikov/ProveIt/tree/aab6be85dafac67d1f6466c10a992eb6dff128ac/SetTheory/Cardinals/docs/reports/generating-functions-and-asymptotics/oeis-sequence-asymptotics/a215561-fixed-composition-excursions)

## Four marked steps

Give a letter $i$ the displacement $5-2i$. The condition on prefixes is exactly that the resulting partial sums are nonnegative. Give steps $+1,+3,-1,-3$ weights $a,b,c,d$, respectively. Four equal multiplicities force a return to zero. We seek the coefficient of $(abcd)^n$ in the excursion series.

Use local coordinates $A,B,C,D$ with $x=BD$, $y=AC$, $z=BC^2/A$, and put
$$
 H=(1+x)(1+y),\qquad U=1-x-z,\qquad V=1-x-xy/z.
$$
Take $(a,b,c,d)=(AU,B,CV,D)/H$. Each weight is its corresponding coordinate plus terms of total degree at least three. The apparent divisions in $AU$ and $CV$ cancel. The change of variables has an analytic inverse near the origin, and the identity
$$
 H(1-au-bu^3-c/u-d/u^3)
  =(1-Au-BCu^2-Bu^3)(1-C/u-DA/u^2-D/u^3)
$$
holds by multiplication. The nonnegative-height meander series is $H/(1-Au-BCu^2-Bu^3)$. Indeed, multiplying by $1-au-bu^3-c/u-d/u^3$ leaves a constant 1 and terms of negative $u$-degree. Its nonnegative coefficients therefore obey precisely the append-one-step recurrence with empty initial walk. Induction in total degree gives uniqueness. The excursion series is its $u^0$ coefficient $H$. This is the half-line kernel method with separate step markers. [Banderier and Flajolet](https://lipn.univ-paris13.fr/~banderier/Papers/tcs_banderier_flajolet_2002.pdf)

Let $J$ be the determinant of the logarithmic Jacobian of $(a,b,c,d)$ with respect to $(A,B,C,D)$ and put $G=HUVJ$. Then
$$
 a_n=[x^n y^n z^0]\,G(x,y,z)\frac{(1+x)^{4n}(1+y)^{4n}}{U^{n+1}V^{n+1}}.\tag{1}
$$
For the change of variables one may integrate on the four circles of a common small radius $\epsilon$. The changed coordinates differ from the old ones by $O(\epsilon^3)$, so the straight-line homotopy stays in the four punctured disks within the convergence neighborhood, preserving the constant-term integral. The inverse factors $U^{-1},V^{-1}$ expand geometrically since $|x|,|y|,|z|,|xy/z|=\epsilon^2$. The three exponent vectors for $x,y,z$ are linearly independent, making their constant term equal to that in the four original coordinates. Finally $abcd=xyUV/H^4$. These observations give (1). The 16 monomials of $G$ are the table named `inventory` in [terms.py](terms.py). The verifier computes the Jacobian directly and checks this entire Laurent polynomial.

## A single finite sum

For each monomial $g x^r y^s z^w$ of $G$, expand $V^{-n-1}$ in powers of $xy/z$. If the chosen power is $m$, the matching exponent from $U^{-n-1}$ is $m-w$. Only $m\ge\max(0,w)$ contributes. With $q=n-m$, extraction of $y$ gives a binomial coefficient. Before taking $x$, the contribution is
$$
 g\binom{n+m}{n}\binom{n+m-w}{n}\binom{4n}{q-s}
 [x^{q-r}]\frac{(1+x)^{4n}}{(1-x)^{2n+2+2m-w}}.\tag{2}
$$
All the $s$ in the table are nonnegative, so $0\le q\le n$. A coefficient of negative degree is zero. Substitute $u=x/(1-x)^2$ and $S=\sqrt{1+4u}=(1+x)/(1-x)$ in the univariate residue. The logarithmic differential contributes $(1-x)/(1+x)$. The remaining coefficient is
$$
 [u^{q-r}] S^{4n-1}\left(\frac2{1+S}\right)^h,\qquad h=w+2r-2.
$$
For $h\ge0$ use $((S-1)/(2u))^h$ for the last factor. For $h<0$ use $((1+S)/2)^{-h}$. Thus each original term splits into at most $|h|+1$ binomial terms. Explicitly set $d=\max(0,h)-r$. For $j=0,\ldots,|h|$, write $(j-1)/2=e+t$ with $e\in\{-1/2,0\}$ and $t$ integral. Give the term weight
$$
 c=g\,4^d2^{-|h|}\binom{|h|}j
 \begin{cases}(-1)^{h-j},&h\ge0,\\1,&h<0.\end{cases}
$$
After combining equal tuples $(e,t,d,s,w)$, the 34 terms of [terms.py](terms.py) give
$$
 a_n=\sum_{(e,t,d,s,w,c)} c\sum_{q=0}^n
 4^q\binom{2n-q}{n}\binom{2n-q-w}{n}
 \binom{4n}{q-s}\binom{2n+e+t}{q+d}.\tag{3}
$$
A summand with $n-q<w$ is omitted, implementing the preceding $m-w\ge0$ convention. Lower binomial indices below zero give zero, and half-integral upper indices use the falling factorial. The possible $d$ lie in $[-1,1]$, $s\le2$, $|w|\le1$, and $t-d\le1$.

## A polynomial difference certificate

We use finite polynomial reduction for the hypergeometric summands, in the tradition of Gosper and Zeilberger. [Gosper](https://doi.org/10.1073/pnas.75.1.40) · [Zeilberger](https://sites.math.rutgers.edu/~zeilberg/mamarimY/Zeilberger_y1991_p195.pdf)

 Fix $N\ge10$. For the eight shifts $n=N+i$, take two common summation weights, one for each $e$:
$$
 W_e(q)=\frac{4^q(2N-q-1)!^2(4N)!\,\Gamma(2N+e+1)}
 {N!^2(N+8-q)!^2 q!(q+1)!(4N+30-q)!\,\Gamma(2N+e+16-q)}.
$$
Use $0\le q\le N+8$. The ratios $W_e(q+1)/W_e(q)=A(q)/B(q)$ have
$$
 A(q)=4(N+8-q)^2(4N+30-q)(2N+e+15-q),\qquad
 B(q-1)=(2N-q)^2q(q+1).
$$
After division by $W_e(q)$, each of the summands of (3) for shift $i$ is a polynomial in $q$ times a rational function of $N$. Write $(v)_{\underline j}$ and $(v)_{\overline j}$ for falling and rising products. The polynomial including its scalar multiplier is
$$
\begin{aligned}
&c\frac{(4N+1)_{\overline{4i}}(2N+e+1)_{\overline{2i+t}}}
 {(N+1)_{\overline i}^2}
 (2N+2i-q)_{\underline{2i+1}}
 (2N+2i-w-q)_{\underline{2i-w+1}}\\
&\quad (N+8-q)_{\underline{8-i}}(N+8-q)_{\underline{8-i+w}}
 q_{\underline s}(q+1)_{\underline{1-d}}\\
&\quad (4N+30-q)_{\underline{30-4i-s}}
 (2N+e+15-q)_{\underline{15-2i-t+d}}.\tag{4}
\end{aligned}
$$
The factors impose zeros outside the support of (3), including at $q>N+i$ and when $q-s$, $q+d$, or $N+i-q-w$ is negative. All product lengths in (4) are nonnegative. The choice $N\ge10$ keeps the factorials in the common weight positive and its adjacent ratios valid everywhere needed.

Sum (4) for fixed $e,i$ to obtain $F_{e,i}(q)$. Reduce it linearly modulo the differences
$$
 A(q)Y(q+1)-B(q-1)Y(q).
$$
For $Y=q^j$ the difference has degree $j+4$ with leading coefficient $4-1=3$, so highest-degree cancellation leaves a unique polynomial of degree at most three. Let $M(N)$ be the $8\times8$ matrix whose $i$th column consists of these four coefficients for each of the two $e$'s. Every eliminated term sums to zero with weight $W_e$: the interior terms telescope, the top endpoint has $A(N+8)=0$, and $B(-1)=0$ at the bottom. Therefore $M(N)(P_0(N),\ldots,P_7(N))^T=0$ proves the asserted recurrence.

Multiplying (4) by the common factor $((N+1)_{\overline7})^2$ makes it polynomial in both $N,q$ of total degree at most 78. This follows by adding the product lengths in (4), including the remaining common factor of degree $14-2i$. Reduction preserves total degree because $A(q)(q+1)^j-B(q-1)q^j$ has total degree at most $j+4$ and constant leading coefficient in $q$. Hence each cleared entry of $M$ has degree at most 78 in $N$. The eight identities to be checked have degree at most $78+63=141$. [verify.py](verify.py) checks them at $N=0,\ldots,141$ by exact rational arithmetic. Evaluating the polynomial computation at small $N$ here does not evaluate the factorial formula for $W_e$. The ten recurrence instances $N=0,\ldots,9$ are checked from the original prefix condition by removing the last letter. This proves the statement throughout its claimed range.

The operator was obtained from the signed seven-column minors of seven independent rows of $M$. Their common polynomial factor has degree 413 after the common denominator is cleared. [reconstruct.py](reconstruct.py) reproduces all eight primitive integer polynomials. The verification only needs the supplied coefficient file, [fourrec.py](fourrec.py) and [terms.py](terms.py); it uses SymPy and python-flint. Arithmetic in the certificate is exact. The seven-term initial data and the recurrence also reproduce every one of the 134 entries of the [published b-file](https://oeis.org/A215562/b215562.txt).
