# A discriminant-1272 family of cube-product partitions

Let p be a prime other than 2, 3 and 53. There exist positive integers x,y with
$$
p=2x^2+36xy+3y^2
$$
if and only if p is 11 or 17 modulo 24 and is a quadratic nonresidue modulo 53. In particular this covers half the primes in the previously residual progression 11 modulo 24. The three displayed summands have product $(6xy)^3$.

The 2012 question attributes the original prime partition problem to Prof. Gandhi’s notebook. Zander proposed binary forms with cube-product summands in a June 2012 comment; David Speyer noted the Eisenstein prime family in the same discussion. In 2014 Speyer investigated the additional discriminants 85 and −255, and Will Jagy proved positivity for the Eisenstein form and the discriminant-eight form, described a discriminant −6936 family, and proved positivity for a discriminant-605 family. The present result applies that general method with a different discriminant and gives a full criterion for its positive cone. [Original question](https://math.stackexchange.com/questions/158595) · [Zander’s quadratic forms](https://math.stackexchange.com/questions/158595#comment368875_158595) · [Speyer’s Eisenstein observation](https://math.stackexchange.com/questions/158595#comment369087_158595) · [Speyer’s answer](https://math.stackexchange.com/a/904251) · [Jagy’s answer](https://math.stackexchange.com/a/904637) · [OEIS A375580](https://oeis.org/A375580)

## The integral representation

Set $X=x+9y$, so the form becomes $2X^2-159y^2$. Necessity follows modulo 3, 8 and 53. Modulo 3 a represented prime is 2. Modulo 8, y must be odd, giving residue 3 when x is even and 1 when x is odd. Modulo 53 the value is twice a nonzero square; 2 is a nonresidue modulo 53.

Conversely, suppose the stated conditions on p hold. For p≡11 or 17 modulo 24, quadratic reciprocity gives $(6/p)=-1$. Since 53≡1 modulo 4, $(53/p)=(p/53)=-1$, so $(318/p)=1$. Choose an integer r with $r^2\equiv318\pmod p$. The integral form
$$
F(u,v)=p u^2+2r uv+\frac{r^2-318}{p}v^2
$$
has discriminant 1272 and represents p.

Choose a nonzero integer vector minimizing the absolute value of F. The discriminant is nonsquare, so this minimum is positive. The vector is primitive, since dividing out a nontrivial common factor would strictly decrease the absolute value. Complete it to an integral basis and shear the second basis vector by an integer multiple of the first. In these coordinates F has coefficients $(a,b,c)$ satisfying $|b|\le|a|\le|c|$. The second inequality follows by minimality of the first value. The discriminant identity implies $ac<0$ and $4a^2\le1272$, so $1\le|a|\le17$.

Write $b=2z$, which is possible since $4\mid1272$. Now $z^2\equiv318\pmod{|a|}$. None of 5, 7, 11, 13 or 17 can divide a: the residues of 318 are respectively 3, 3, 10, 6 and 12, all nonsquares. Reduction modulo 4 and 9 excludes $4\mid a$ and $9\mid a$. Thus $|a|\in\{1,2,3,6\}$. Every prime dividing a also divides z, hence $a\mid z$. As $2|z|\le|a|$, z=0. The transformed form is
$$
a u^2-(318/a)v^2.
$$

The integers −1 and 6 are squares modulo 53 (for instance $23^2\equiv-1$ and $18^2\equiv6$). Since p is a nonresidue there, $|a|=1,6$ are impossible. At $a=-2$ or $-3$ the represented numbers modulo 3 are 0 or 1. It follows that p is represented by $2u^2-159v^2$ or $3u^2-106v^2$. These forms are integrally equivalent since
$$
3(6u+53v)^2-106(u+9v)^2=2u^2-159v^2
$$
and the substitution has determinant one.

## Positivity

Choose positive U,V representing $p=2U^2-159V^2$ with V minimal. Signs can be changed separately and neither coordinate vanishes for these primes. The substitution
$$
(U,V)\longmapsto(107U-954V,\;107V-12U)
$$
preserves this form. If U=9V then $p=3V^2$, which was excluded. If U<9V, positivity of p gives $U/V>\sqrt{159/2}>53/6$. Hence $106V<12U<108V$, so the new second coordinate has absolute value strictly less than V. It cannot vanish since p cannot equal twice an integer square. Taking absolute values yields a contradiction. Therefore U>9V. The positive integers $x=U-9V, y=V$ give the claimed partition.

## Scope and density

Consider primes satisfying all of the following:

* p≡11 modulo 24 and $(p/53)=-1$.
* $(p/17)=1$.
* At least one of $(p/5),(p/11)$ is −1.

These primes are represented by the new positive form and by none of Jagy’s four displayed affirmative forms. The first two Jagy forms exclude the residue class 11 modulo 24. His $14x^2+36xy+147y^2$ is 14 times a square modulo 17, and 14 is a nonresidue. His $x^2+25xy+5y^2$ is a square modulo both 5 and 11. By the Chinese remainder theorem and the prime number theorem in fixed progressions, this subfamily has relative density $(1/8)(1/2)(1/2)(3/4)=3/128$ among all primes. Speyer's additional forms were presented without an all-positive coverage theorem. An exhaustive finite comparison over positive x,y finds, for example, that none of his displayed cube-product forms represents 443; the new form gives $443=8+360+75$ with product $60^3$. [Speyer](https://math.stackexchange.com/a/904251) · [Jagy](https://math.stackexchange.com/a/904637)

There is also an all-integer consequence. Jagy's first two forms cover six of the eight reduced residue classes modulo 24. Among the two residual classes his discriminant-605 theorem covers primes that are quadratic residues modulo both 5 and 11, apart from its finite lower cutoff. The new theorem additionally covers the nonresidues modulo 53 in the class 11 modulo 24. Ignoring the finitely many primes dividing the moduli or below the cited cutoff, the combined arithmetic progressions leave a fraction
$$
\frac18\frac34+\frac18\frac34\frac12=\frac9{64}
$$
of the reduced prime classes modulo $24\cdot5\cdot11\cdot53$. Zander and Speyer observed in the original discussion that a multiple of a covered integer has a cube-product partition by scaling all three summands. The number of exceptional positive integers up to X is therefore $O\bigl(X/(\log X)^{55/64}\bigr)$. To see this, take the completely multiplicative indicator g of integers supported on the remaining prime classes and the finite exceptional primes. Mertens' theorem in progressions gives $\sum_{m\le X}g(m)/m\ll(\log X)^{9/64}$ by the Euler product. Expanding $\log n=\sum_{p^k\mid n}\log p$ and using Chebyshev's bound for the sum over prime powers gives $\sum_{n\le X}g(n)\log n\ll X\sum_{m\le X}g(m)/m$. Splitting at $\sqrt X$ gives the stated exponent. This uses the previously published sieve argument with the smaller set of remaining progression classes. [Zander on scaling](https://math.stackexchange.com/questions/158595#comment368777_158595) · [Speyer on the all-integer problem](https://math.stackexchange.com/questions/158595#comment368937_158595) · [Williams, Mertens’ theorem for arithmetic progressions](https://people.math.carleton.ca/~williams/papers/pdf/057.pdf)

The [exact checking program](verify.py) enumerates positive form values up to a selected bound. Through two million it checks all 9,279 primes in the new residue-11 family. The congruence-disjoint subfamily contributes 3,485 primes, of which 2,142 also evade every positive cube-product form displayed by Speyer. These counts are supplementary to the all-primes proof.
