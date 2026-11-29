# Greedy cube averages for all positive indices

In Derek Orr’s greedy sequence, each term is the least unused nonnegative integer that makes the running average a cube. For every $j\ge0$ the term at index $2j+1$ is $j^3$. For every $j\ge1$ the term at index $2j$ is $7j^3-9j^2+5j-1$. Both parity subsequences are cubic polynomials, which proves Colin Barker’s fourth-difference recurrence for all indices greater than eight. [OEIS A245621](https://oeis.org/A245621) · [Registered statement](https://github.com/lefttosolve2/open-math-agents/pull/36215)

Jacklarmer identified the arithmetic obstruction in the greedy construction. Our [greedy induction and continued-fraction certificate](proof.md) prove the formulas as long as $f(x)=7x^3-9x^2+5x-1$ avoids cubes, and exclude every positive integral solution to $f(x)=y^3$ with $x\le10^{100000}$. We now exclude every larger solution. We use an effective global height bound, the Mordell–Weil group of a specific curve in Cremona’s tables, and a four-dimensional lattice. All rounding inequalities used below are verified by [a reproducible integer and ball-arithmetic calculation](verify_elliptic.py). The elliptic-logarithm method for integral points on plane cubics is classical. [Jacklarmer’s reduction](https://lefttosolve.com/api/desk/board?problem=oeis-a245621) · [Stroeker and de Weger](https://deweger.net/papers/%5B29%5DStdW-EllCubic-ActaArith%5B1999%5D.pdf)

## An initial height bound

Suppose $x>10^{100000}$ and $y^3=f(x)$. Then $0<y<2x$. The polynomial has discriminant $-44$. Apply Theorem 2.1 of Bérczes, Evertse and Győry over the rationals, with only the real place in $S$, $b=1$, $m=n=3$, and coefficient height $\widehat h=\log9$. Their result gives
$$\log x\le 18^{10206}9^{1944}<10^{14667}.$$
Here $\log$ denotes the natural logarithm. [Bérczes, Evertse and Győry, Theorem 2.1](https://publi.math.unideb.hu/paper/1797/download/10_5486_PMD_2013_5748.pdf)

Set $H=-24x^2+18x-2$ and $J=27x^3-117x^2+81x-17$. Direct expansion gives $J^2=H^3+297 f(x)^2$. Thus
$$P=(U,V)=(H/y^2,J/y^3)\in E(\mathbb Q),\qquad E:\ V^2=U^3+297.$$
Cremona’s curve 13068k2 has trivial torsion and a full Mordell–Weil basis $P_1=(-6,9)$, $P_2=(12,45)$. We use this published group computation. The rational point $P$ therefore has a representation $mP_1+nP_2$ with $m,n\in\mathbb Z$. [Cremona’s generator table, line 20647](https://github.com/JohnCremona/ecdata/blob/6fedd3ab463a70e52061ebc0b04832ad19fd2e01/allgens/allgens.10000-19999#L20647)

Write $h(a/b)=\log\max(|a|,b)$ in lowest terms with $b>0$. Doubling on $E$ sends $a/b$ to the ratio of
$$A=a^4-2376ab^3,\qquad B=4a^3b+1188b^4.$$
The identities
$$4a^2b A+(2673b^3-a^3)B=3175524b^7,\qquad (264b^3+a^3)A+528ab^2 B=a^7$$
give $\gcd(A,B)\mid3175524$. Taking the identity corresponding to the larger of $b,|a|$ gives $\max(|A|,|B|)\ge \max(|a|,b)^4/793$. The opposite bound is $2377\max(|a|,b)^4$. Hence $|h(U(2R))-4h(U(R))|<24$ for any nonzero rational $R$. The curve has trivial torsion, so all doublings used here stay finite. Telescoping gives $|q(R)-h(U(R))|<8$ for the canonical height in the normalization $q(R)=\lim_{k\to\infty}4^{-k}h(U(2^kR))$.

The sum $P_1+P_2$ has first coordinate $-2$. Five exact doublings from the three starting coordinates, with error $8/4^5$ in the three rescaled heights, give $q(P_1)>0.50$, $q(P_2)>0.90$ and $|q(P_1+P_2)-q(P_1)-q(P_2)|/2<0.27$. The quadratic-form property of canonical height yields $q(P)>(m^2+n^2)/5$ when $(m,n)\ne(0,0)$. On the other hand $h(U)\le\log(44x^2)$. Together with the initial bound these inequalities give
$$|m|,|n|<10^{8000}.$$

## Approach to the point at infinity of the original cubic

Put $t=1/x$. As $t\to0^+$, $P$ tends to $P_* =(-24/\sqrt[3]{49},27/7)$ on $E(\mathbb R)$. More explicitly, with $D(t)=7-9t+5t^2-t^3$,
$$ U(t)=(-24+18t-2t^2)D(t)^{-2/3},\qquad V(t)=(27-117t+81t^2-17t^3)/D(t).$$
For $0\le t\le1/1000$ we have $6<D(t)\le7$, $|D'(t)|\le9$, $V(t)>3$ and $|U'(t)|<50$, the last bound following by differentiation of the displayed formula.

Let $e=-\sqrt[3]{297}$ be the real root of $U^3+297$ and let $c,\bar c$ be the two complex roots. On the upper arc $V>0$ of $E(\mathbb R)$ take the real elliptic logarithm normalized modulo one,
$$L(U)=\Omega^{-1}\int_U^\infty\frac{dz}{2\sqrt{z^3+297}},\qquad
\Omega=2\int_e^\infty\frac{dz}{2\sqrt{z^3+297}}.$$
The other arc takes the negative sign. This uniformizing coordinate is additive modulo one. The change of variable $z=U+s$ identifies the integral with Carlson’s $R_F(U-e,U-c,U-\bar c)$. The conjugate square roots have positive product along the integration path. The verifier gives $\Omega>1$. Consequently $|dL(U(t))/dt|=|U'(t)|/(2\Omega V(t))<10$ on the indicated interval. With $\alpha=L(-6)$, $\beta=L(12)$ and $\gamma=L(U(0))$, there exists $k\in\mathbb Z$ with
$$|m\alpha+n\beta+k-\gamma|<10/x.$$

## A lattice certificate

Take $C=10^{40000}$. Compute the unique integers $a=\lfloor C\alpha\rfloor$, $b=\lfloor C\beta\rfloor$, $c_0=\lfloor C\gamma\rfloor$ by enclosing each real logarithm using Arb. Form the lattice with row basis
$$
(1,0,0,a),\quad(0,1,0,b),\quad(0,0,1,c_0),\quad(0,0,0,C).
$$
Every nonzero vector has Euclidean norm greater than $10^{8888}$. The verifier obtains a shorter basis and checks the integer change of basis and its determinant $\pm1$. If $D_j$ denotes the determinant of the Gram matrix of the first $j$ new rows, with $D_0=1$, it verifies $D_j>10^{17776}D_{j-1}$ for all four rows. These ratios are the squared Gram–Schmidt lengths. In a nonzero integral linear combination, projecting away the rows before its last nonzero coefficient proves the claimed norm bound. This certificate requires no assumption on the quality of the basis reduction algorithm.

However $(m,n,-1,ma+nb-c_0+kC)$ belongs to the lattice. Its last coordinate has magnitude at most $10C/x+|m|+|n|+1$. Our bounds $x>10^{100000}$ and $|m|,|n|<10^{8000}$ give a vector of norm below $5\cdot10^{8000}$. Its third coordinate makes it nonzero. The contradiction excludes the entire upper range. Combined with the finite continued-fraction proof and the greedy induction, this establishes all three registered identities.


## Shorter finite verification

The two parts of the argument also meet at $10^{26}$, which makes the entire proof quick to reproduce. The same 40,000-digit lattice contradicts $x>10^{40002}$, since its last coordinate is then bounded by $1+|m|+|n|+1$. We may consequently use $q(P)\le 2\log x+\log44+8$ with $x\le10^{40002}$, giving $|m|,|n|<1000$. These coefficient bounds apply to proposed solutions $x>10^{26}$, which are still on the same upper arc.

Repeat the construction with $C=10^{24}$. The verifier checks that all four squared Gram–Schmidt lengths exceed $10^8$. If $x>10^{26}$, the last coordinate of the lattice vector has magnitude below $2002$, its first two coordinates have magnitude below $1000$, and the third is $-1$. Its norm is below $10^4$, a contradiction. Thus **every positive integral solution would have $x\le10^{26}$**. Running the [exact continued-fraction verifier](check_cf.py) at decimal exponent 26 then checks 50 common partial quotients and 29 eligible candidates, finding no solution. Reproduce both calculations with Python 3 and python-flint 0.8.0.

```sh
python verify_elliptic.py
python check_cf.py 26
```
