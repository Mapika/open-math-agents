# The proposed degree-23 recurrence for Boyd's floor sequences

For an integer $a\ge2$, put $u_0=a$, $u_1=a^2-a+1$, and $u_{n+2}=\lfloor u_{n+1}^2/u_n\rfloor$. David Boyd proposed the generating function $F_a/D_a$ for $a\ge2849$, where

$$F_a=a+x-x^2-x^4-x^{22},\qquad D_a=1+x-xF_a.$$

This is the large-parameter proposal on p. 338 of the 1993 chapter (p. 7 of the annotated edition). The same passage also identifies the denominator as PVD. The 2016 proposal for $a=6$ uses a different polynomial and is a separate question. [Boyd, original chapter](https://doi.org/10.1093/oso/9780198536680.003.0025) · [Annotated chapter](https://www.researchgate.net/publication/262181133_Linear_recurrence_relations_for_some_generalized_Pisot_sequences_-_annotated_with_corrections_and_additions) · [Boyd's 2016 OEIS comment](https://oeis.org/A275904/internal)

**Theorem.** For every integer $a\ge9$, the coefficients $c_n=[x^n]F_a/D_a$ agree with $u_n$ through $n=17$, and $c_{18}=u_{18}+1$. For every integer $a\ge7$, even an eventual recurrence with this denominator is impossible for $(u_n)$.

## A direct counterexample

At $a=2849$, coefficient extraction and ordinary integer division give

```
c16 = 53374407258432204639148024439250641921776813167508546126988
c17 = 152010330606445982315304048800244723004377699747499094824367229
c18 = 432925474922824402280817701085367984708366391478972003144432226659
c17² − c16 c18 = −1422199164432070194489132504334307163834651
```

The negative determinant rules out the proposed generating function by the defining floor inequality. The accompanying Lean theorem `boyd_large_floor_false` uses the interior parameter 2850. It directly evaluates the true orbit, multiplies its series by the printed denominator and finds that the coefficient of $D_a\sum u_n x^n-F_a$ at degree 18 equals $-1$. The Lean proof covers the refutation of the printed formula.

## Uniform first discrepancy

Coefficient extraction gives

$$c_n=[x^n]F_a+(a-1)c_{n-1}+c_{n-2}-c_{n-3}-c_{n-5}-c_{n-23},$$

with $c_j=0$ for negative $j$. In particular $c_0=a$ and $c_1=a^2-a+1$. Put $t=a-9$ and $w_n=c_n-\mathbf1_{n=18}$. For $2\le n\le18$, compute $R_n=c_{n-1}^2-c_{n-2}w_n$ and $S_n=c_{n-2}-R_n$ as integer polynomials in $t$. Successive applications of the displayed recurrence give nonnegative coefficients for both polynomials and a strictly positive constant coefficient for $S_n$ at every index. The accompanying `check_prefix.py` gives the complete integer-polynomial calculation. In particular the coefficients of $c_{16}c_{18}-c_{17}^2$, ordered by ascending powers of $t$, are

```
23657136011, 109622063606, 120230375746, 66534527310, 22774708458,
5268075640, 859485032, 100654400, 8449705, 497907, 19604, 464, 5.
```

Thus $0\le R_n<c_{n-2}$ for every $t\ge0$. The floor rule and induction give $u_n=w_n$ throughout the stated range.

## An obstruction at every onset

In fact, for $a\ge7$, no strictly positive, log-concave infinite sequence of **rational numbers** satisfies the homogeneous recurrence with denominator $D_a$ at all sufficiently large indices. To see this, expand

$$D_a(x)=1-(a-1)x-x^2+x^3+x^5+x^{23}.$$

On the unit circle the term $-(a-1)x$ strictly dominates the sum of the other five terms. Rouché's theorem gives a single zero in the open unit disk and none on its boundary. Since $D_a(0)=1$ and $D_a(1)=4-a<0$, the inner zero $s$ belongs to $(0,1)$. The polynomial $D_a$ is monic with constant term 1. In a nontrivial factorization over the rationals, Gauss's lemma would give a monic integer factor containing no inner root. The absolute product of that factor's roots would exceed 1, whereas its constant term would have absolute value 1. Thus $D_a$ is irreducible, and its roots are simple.

Descartes' rule gives at most two positive roots. There is a second positive root $R>1$ by the intermediate value theorem. Now $D_a(-1)=a-4>0$ and

$$D_a(-R)=D_a(-R)+D_a(R)=2(1-R^2)<0.$$

Hence $D_a$ has a root $-r$ with $1<r<R$. In particular its reciprocal polynomial does not have a positive real root of largest subdominant modulus, contrary to the PVD property attributed to it.

Suppose a positive rational sequence $(v_n)$ obeys the proposed eventual recurrence. Its generating series $V$ is a rational function with denominator dividing $D_a$ over $\mathbb Q$. Positivity excludes a polynomial, so irreducibility forces the whole denominator in lowest terms. Its unique smallest-modulus pole $s$ is simple. Partial fractions give $v_n=C s^{-n}+o(s^{-n})$ for some nonzero $C$, and positivity gives $C>0$. Consequently $v_{n+1}/v_n\to 1/s$. By log-concavity these quotients decrease weakly, so $b_n=v_{n+1}-v_n/s\ge0$. Their generating function is

$$\sum_{n\ge0} b_nx^n=\frac{(1-x/s)V(x)-v_0}{x}.$$

The pole at $s$ cancels and every other pole of $V$ survives. The radius of convergence is positive and at most $r$ because of the pole at $-r$. Pringsheim's theorem forces a singularity at the positive real point equal to that radius. The only remaining positive pole is $R>r$. This contradiction proves the assertion. This argument uses the classical positive-singularity theorem and is closely related to Boyd's discussion of the second root and his annotated addendum to §1.

The floor orbit is positive and weakly increasing by induction from $u_1\ge u_0>0$. Its defining inequality $u_{n+2}u_n\le u_{n+1}^2$ gives the required log-concavity. The proof excludes the displayed denominator at every onset and leaves recurrence with other characteristic polynomials open.
