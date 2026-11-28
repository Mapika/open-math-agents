# Shifted divisor sums from even arithmetic cores

Let $\sigma$ denote the sum of positive divisors. Assume Dickson's conjecture for four admissible affine linear forms. For every even integer $d\ge2$ and every positive $h$, there are infinitely many $n$ satisfying
$$
\sigma(n+h)=\frac{\sigma(hd)}{d\sigma(h)}\,\sigma(n).
$$
In particular, if $\sigma(d)=kd$ and $\gcd(h,d)=1$, this gives the integer multiplier $k$. The cores $d=6,120,30240$ give $k=2,3,4$, respectively. For example the triperfect core $120=2^3\cdot3\cdot5$ gives the full shift-one, multiplier-three infinitude conditional on the four-linear-form hypothesis.

Fatehizadeh and Luca's Theorem 5.1 gives the shift-one, multiplier-two benchmark under Schinzel's Hypothesis H, also treated in Fatehizadeh's earlier Theorem 4.1. Their proof pairs two affine prime factors with two other affine prime factors times 6. Here the choice of the four forms depends on an arbitrary even core. Ford proved an unconditional positive-proportion theorem for shifts when the multiplier is one. The universal, unconditional Conjecture 5.4 remains open. [Fatehizadeh–Luca](https://arxiv.org/html/2609.04980#S5) · [Fatehizadeh](https://arxiv.org/abs/2605.21524) · [Ford](https://academic.oup.com/imrn/article/2022/5/3561/5896974)

## A family with difference one

Put $m=3d$, $A=d(m-1)$ and $B=dm-1$. Their gcd is one since $\gcd(B,d)=1$ and $\gcd(m-1,B)=\gcd(3d-1,d-1)=\gcd(2,d-1)=1$. Choose one integral point on $AX-BY=2-d$. The general solution is $X=X_0+Bt$, $Y=Y_0+At$ for $t\in\mathbb Z$. Define
$$
P=dmX-1,\qquad Q=Y-1,\qquad R=X-1,\qquad S=mY-1 .
$$
Expanding gives $dRS-PQ=AX-BY+d-1=1$.

## Admissibility

For any prime $p$, the line traced by $(X,Y)$ modulo $p$ consists of all solutions to $AX-BY=2-d$. This follows from $\gcd(A,B)=1$ and the direction vector $(B,A)$. Each form excludes at most one residue of $t$ unless it vanishes identically. To check the latter possibility:

* If $p\mid A$ and $p\mid d$, then $Y=2\pmod p$ and $m=0\pmod p$. Thus $Q=1$, $S=-1$, $P=-1$, and $R$ varies.
* If $p\mid A$ and $p\nmid d$, then $m=1\pmod p$ and $B=d-1\ne0\pmod p$. Hence $Q=S=-1/(d-1)\pmod p$, and $X$ varies. The coefficients of $X$ in $P,R$ are nonzero.
* If $p\mid B$, then $dm=1\pmod p$ and $A=1-d\ne0\pmod p$. Thus $P=R=1/(1-d)\pmod p$ and $Y$ varies. The coefficients of $Y$ in $Q,S$ are nonzero.
* Otherwise both $X$ and $Y$ vary. A coefficient divisible by $p$ in $P$ or $S$ makes the corresponding form constant $-1$.

For $p\ge5$ at most four residues are excluded. For $p=3$, both $P$ and $S$ are constant $-1$, leaving at most two excluded residues. For $p=2$, the first case leaves exactly one excluded residue. Thus there is no fixed prime divisor. In particular the forms are primitive. They have positive slopes $dmB,A,B,mA$, respectively. Within each of the pairs $(P,Q)$ and $(R,S)$ the slopes differ since $dmB>A$ and $mA>B$ for $d\ge2$. All four slopes are distinct since $A<B<mA<dmB$.

Dickson's conjecture now makes all four forms simultaneously prime for infinitely many $t$. We may take them all larger than $hd$ and discard the finitely many coincidences within each pair. For $n=hPQ$ we obtain $n+h=hdRS$. Multiplicativity gives
$$
\sigma(n)=\sigma(h)(dmX)Y,\qquad
\sigma(n+h)=\sigma(hd)X(mY).
$$
Their ratio has the claimed value. The products $hPQ$ grow strictly with sufficiently large positive $t$.

## An exact example

For core 120 one integral solution is obtained by taking $X_0=(2-d)A^{-1}\bmod B$ in $[0,B)$, $Y_0=(AX_0+d-2)/B$ and $t=11834$. This gives $(P,Q,R,S)=(22085513913599,509830441,511238747,183538959119)$ and $n=11259867298281814067159$ for shift one. The [standalone checker](shifted_divisor_multiperfect.py) tests every trial divisor up to the square root for each displayed prime. It also checks the four factors at core 6, both shift identities for several $h$, and admissible residues for every even core through 300 and every prime below 60.
