# The first three exponential terms for circular Carlitz compositions

Let $a_n$ count the circular compositions of $n$ up to rotation in which adjacent parts differ, with the singleton $(n)$ admitted. Write $\rho$ for the positive solution in $(0,1)$ of $\sum_{j\ge1}\rho^j/(1+\rho^j)=1$. Then
$$
n a_n=\rho^{-n}+\mathbf1_{2\mid n}\rho^{-n/2}
       +2\mathbf1_{3\mid n}\rho^{-n/3}+O\bigl(n(6/5)^n\bigr).
$$
In particular, $n a_n\rho^n\to1$, as conjectured by Václav Kotěšovec on 6 September 2017. The second and third scales both exceed $6/5$, so the expansion identifies the contributions from half-turn and third-turn rotations. [OEIS A106369](https://oeis.org/A106369)

**The known enumerative input.** Put $D(z)=1-\sum_{j\ge1}z^j/(1+z^j)$ and $G(z)=-\log D(z)-\sum_{j\ge1}\log(1+z^j)$, with branches determined near zero by $\log 1=0$. Hadjicostas proved the exact rotation-class generating function
$$
\sum_{n\ge1} a_n z^n=\frac z{1-z}+\sum_{k\ge1}\frac{\varphi(k)}k\,G(z^k).
$$
The rational term counts the admitted singletons. His classes are exactly the ones counted by selecting one lexicographically least rotation of each eligible list, including periodic lists whose least rotation occurs at several positions. The formula and its totient weights are due to Hadjicostas. [Hadjicostas (2017), Theorem 6, equations (16)–(17)](https://cs.uwaterloo.ca/journals/JIS/VOL20/Hadjicostas/hadji5.pdf) · [OEIS A106369, generating function](https://oeis.org/A106369)

**The leading term without computation.** Knopfmacher and Prodinger established that $1/D(z)$ has a unique dominant simple pole at $\rho$ in their analysis of ordinary linear Carlitz compositions. We give a short proof of that input to make the circular limit self-contained. [Knopfmacher and Prodinger (1998), p. 580](https://mathweb.ucsd.edu/~ebender/comp.papers/119-Carlitz_plus.pdf)

The series defining $D$ converges locally uniformly in $|z|<1$. The real sum $1-D(r)$ increases strictly from zero to infinity as $r$ increases to one, and its derivative at its unique positive root of $D$ is strictly positive. Thus $D$ has a simple zero at $\rho$. For $|w|=t<1$,
$$
 \Re\frac{w}{1+w}=\frac{\Re w+t^2}{1+2\Re w+t^2}\le\frac t{1+t},
$$
with equality precisely when $w=t$. Applying this to all powers of $z$ shows that $D$ has no zero in $|z|\le\rho$ other than $\rho$ itself. The strict inequality for nonpositive-ray points already holds for the first summand.

The zeros of $D$ are isolated, so for some $r$ between $\rho$ and $\sqrt\rho$ the quotient $D(z)/(1-z/\rho)$ is holomorphic and nonzero on a disk containing $|z|\le r$. It therefore has a holomorphic logarithm there. The series of $\log(1+z^j)$ converges normally on compact subdisks of the unit disk, and $G(w)=O(w)$ at zero. The terms $k\ge2$ in the known formula converge normally on a disk containing $|z|\le r$ since $r^2<\rho$ and $\varphi(k)/k\le1$. Consequently $\sum a_nz^n+\log(1-z/\rho)$ is holomorphic on that disk. Cauchy's coefficient bound gives $a_n=\rho^{-n}/n+O(r^{-n})$, which proves the conjecture.

**The next two scales.** Let $R=5/6$. The accompanying rational-arithmetic certificate proves that $D$ has exactly one zero, counted with multiplicity, in $|z|<R$ and has no boundary zeros. Also $1/2<\rho<R^3$. The lower bound follows by comparison with $\sum_{j\ge1}(1/2)^j=1$, and even the first eight terms at $R^3$ have sum greater than one. In particular $R^4<\rho$. The same logarithm argument shows that $G(w)+\log(1-w/\rho)$ extends to a disk containing $|w|\le R$. For $k=1,2,3$ remove the corresponding logarithmic singular terms from Hadjicostas's formula. The terms $k\ge4$ are analytic and converge normally on a neighborhood of $|z|\le R$ by $R^4<\rho$. The remainder has coefficients $O(R^{-n})$. The coefficient of $-(\varphi(k)/k)\log(1-z^k/\rho)$ is $\mathbf1_{k\mid n}\varphi(k)\rho^{-n/k}/n$, giving the stated expansion.

**Reproducing the zero count.** Run `python3 verify.py`. Every assertion uses exact integers or rational numbers. Let $D_J$ retain the first $J=36$ summands. Its uniform tail on the circle has bound
$$
 E=\frac{R^{J+1}}{(1-R)(1-R^{J+1})}.
$$
Parameterize each quadrant by a rotation of $R(1-t^2+2it)/(1+t^2)$ for $0\le t\le1$. The speed is at most $2R$. With $H=4096$ equal parameter intervals per quadrant, the change of $D_J$ along any mesh interval has bound
$$
 M=\frac{2R}{H}\sum_{j=1}^{J}\frac{jR^{j-1}}{(1-R^j)^2}.
$$
At the mesh points, round each coordinate of each successive power to the grid $B^{-1}\mathbb Z$, where $B=2^{48}$. Multiplication uses the exact circle point. The error in each approximate power is at most $e=2/[B(1-R)]$ by induction. The exact difference identity for $w/(1+w)$ gives a term error at most $e/[(1-R)(1-R-e)]$, in addition to at most $2/B$ for rounding the evaluated term. Thus the mesh sample error for $D_J$ is at most $U=J(e/[(1-R)(1-R-e)]+2/B)$.

The code verifies that every sampled value has modulus strictly greater than $1/16$, that $E+M+U<1/16$, and that $M+2U<1/16$. On each mesh interval, both the true image under $D$ and the straight segment joining the two rounded samples lie in the open disk of radius $1/16$ about the first sample. The straight homotopy between these closed curves avoids zero. Finally, the program counts oriented crossings of the positive imaginary ray by the sample polygon, using exact determinants, and obtains winding number one. No vertex lies on the ray, and no edge passes through zero. The argument principle gives the certified root count.
