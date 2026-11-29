# The first two corrections for ordered frequencies of five letters

Let $a(n)$ count words on five labelled letters whose frequencies are weakly decreasing in the prescribed order, including zero frequencies. The conjectured leading term is $5^n/120$. The next two terms are
$$
 \frac{120a(n)}{5^n}
 =1+5\sqrt{\frac{5}{\pi n}}
 +\frac{75/4+50/\sqrt3}{\pi n}
 +O(n^{-3/2}).
$$
Kotěšovec's 2013 program for A226875 already gives the underlying seven cycle types. The four-letter exponential generating function is credited to Vladeta Jovović, and for three letters Kotěšovec recorded correction terms in 2014. Xinjun Wang subsequently proved the four-letter leading asymptotic with a tie bound. Here we extract the coefficients for five letters. [Five letters, A226875](https://oeis.org/A226875) · [Four letters, A092429](https://oeis.org/A092429) · [Three letters, A092255](https://oeis.org/A092255) · [Wang's four-letter proof](https://doi.org/10.5281/zenodo.20564977)

Take a uniform random word and write $C_i$ for its five letter counts. For a fixed word the number of relabellings giving the prescribed order is the product of the factorials of the multiplicities of equal counts, including the zero count. This is also the number of permutations fixing its count vector. Summing over words gives the exact identity
$$
 \frac{120a(n)}{5^n}
 =\sum_{\sigma\in S_5}\Pr(C_i=C_{\sigma(i)}\text{ for every }i).
$$
The identity permutation contributes 1. In each nonsingleton cycle select one base letter. Record the differences between every other count in that cycle and its base count. The event is that the sum of $n$ independent increments in $\mathbb Z^r$ is zero, where $r=5-\#\text{cycles}(\sigma)$ includes all singleton cycles in the cycle count. A non-base letter contributes a unit vector, its base contributes minus the sum of that cycle's unit vectors, and any fixed letter contributes zero. Thus the increments have mean zero and positive definite covariance $\Sigma$.

For completeness, for these finite step sets the return probability is $O(n^{-r/2})$. Indeed it equals $(2\pi)^{-r}\int_{[-\pi,\pi]^r}\phi(t)^n\,dt$, where $\phi(t)=\mathbb E\exp(i t\cdot Z)$ for one increment $Z$. Modulus one means the phases agree on every step. Differences of steps span $\mathbb R^r$ because their affine span contains zero and all the unit vectors, so there are only finitely many such points on the torus. Near each, the modulus equals its value after translation to zero and is bounded by $\exp(-c\|t\|^2)$. Away from these neighbourhoods it is uniformly less than one.

For $r=1,2$ below, both zero and the unit vectors are steps. Hence the origin is the only modulus-one point on the torus. Taylor expansion gives
$$
 \Pr(\text{return at }n)=\frac{1}{(2\pi n)^{r/2}\sqrt{\det\Sigma}}+O(n^{-(r+1)/2}).
$$
To see the error, near zero subtract the Gaussian $\exp(-nt^T\Sigma t/2)$ from $\phi(t)^n$. Factoring the difference of $n$th powers bounds it by $O(n\|t\|^3\exp(-c n\|t\|^2))$. Integration gives the stated error. For symmetric increments all odd Taylor coefficients vanish and the same argument with $\|t\|^4$ gives $O(n^{-(r+2)/2})$.

Wagner’s result on generalized central trinomial coefficients already gives the asymptotic for one specified tie by taking $(b,c)=(3,1)$. [Wagner](https://arxiv.org/abs/1205.5402)

Each of the ten transpositions has a symmetric one-dimensional step with variance $2/5$. Its return probability is $\sqrt{5/(4\pi n)}+O(n^{-3/2})$. The fifteen products of disjoint transpositions have $r=2$ and covariance $(2/5)I_2$. Each contributes $5/(4\pi n)+O(n^{-3/2})$. The twenty three-cycles have covariance $\frac15\left(\begin{smallmatrix}2&1\\1&2\end{smallmatrix}\right)$, giving $5/(2\pi\sqrt3\,n)+O(n^{-3/2})$ apiece. The other permutations have $r\ge3$ and their combined contribution is $O(n^{-3/2})$, even when a cycle type imposes a divisibility condition on $n$. Adding the three leading contributions gives the formula.
