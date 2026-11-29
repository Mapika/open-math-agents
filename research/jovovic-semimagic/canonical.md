# The generating function for lexicographically least symmetric semimagic matrices of order four

Vladeta Jovovic conjectured the generating function below for A052281 on 25 November 2026. We prove it for every line sum, including zero. For independent permutations of rows and columns, write each orbit's lexicographically least matrix in row-major order. Let $a(n)$ count the orbits whose least matrix is symmetric, all entries being nonnegative integers and every row and column summing to $n$. [Jovovic's revised entry](https://oeis.org/A052281/internal) · [Registered statement](https://github.com/lefttosolve2/open-math-agents/pull/73469)

Define $P$ by its coefficients in ascending degree:
$$
(1,0,2,1,8,9,23,23,43,42,60,59,70,65,76,59,64,48,45,28,33,15,17,9,6,3,1).
$$
Then
$$
\sum_{n\ge0}a(n)x^n
=\frac{P(x)}{(1-x)(1-x^3)^2(1-x^4)^2(1-x^6)(1-x^9)} .
$$
The related A333886 asks whether an orbit contains *some* symmetric matrix. For that condition, an orbit can contribute even when its least member is asymmetric. [A333886 and the prior orbit calculation](https://www.trureturing.org/research/oeis-a333886-symmetric-matrix-orbits/)

### Removing the common minimum

Let $M$ be a counted matrix. Its top-left entry is the smallest entry, because independent permutations can bring any chosen cell to the top left. Subtract that entry $h$ from every cell. Equal margins and symmetry are preserved, and every row-major comparison has the same first difference and sign. The result has top-left zero and line sum $n-4h$. Conversely, adding $h$ to every cell of any normalized matrix recovers a canonical matrix, uniquely given the normalized matrix and $h$. This contributes a factor $1/(1-x^4)$, also accounting for all constant matrices.

Write $a,b,c,d,e,f$ for the six upper off-diagonal entries of a normalized matrix, in row-major order. The line sum must be $a+b+c$. The remaining entries are forced, so the resulting array is
$$
M=\begin{pmatrix}
0&a&b&c\\
a&b+c-d-e&d&e\\
b&d&a+c-d-f&f\\
c&e&f&a+b-e-f
\end{pmatrix}.
$$
Conversely this array is symmetric and has the indicated row and column sums. It is counted exactly when every entry is nonnegative and its row-major tuple is at most each of its 576 row and column permutes. These tests use ordinary linear integer expressions. They include every tie and respect the fixed order on matrices even if the orbit has a stabilizer.

### A finite certificate

The attached [certificate](pieces.json) consists of 148 pairs $(u,R)$ with $u\in\mathbb Z^6$ and $R$ a list of linearly independent integer vectors. Each stands for the set $u+\sum_{v\in R}\mathbb N v$. The [verifier](verify_pieces.py) checks the following finite Presburger and polynomial identities using integer sets in islpy and rational linear algebra in SymPy. Run it beside the certificate with Python 3.13, islpy 2026.2.2 and SymPy 1.14.

1. Form the nonnegative matrix domain. For each pair of permutations, remove precisely the tuples whose permuted row-major image is lexicographically smaller. Concretely, if $O$ and $T$ are the linear maps to the original and permuted 16 entries, pull back the strict lex relation to pairs $(u,v)$ with $T(u)<O(v)$ and intersect with $u=v$.
2. For each certificate pair form its set by existentially quantifying nonnegative integer coefficients. Check disjointness from the union of all preceding sets and equality of the final union with the exact domain from step 1. Check that $R$ has full row rank, which makes every representation within a piece unique. The counts of pieces of ranks one through six are $1,1,22,47,44,33$.
3. Give a vector $w$ the degree $g(w)=w_1+w_2+w_3$, its line sum. The verifier checks $g(u)\ge0$ and every $g(v)>0$. Thus each piece contributes exactly $x^{g(u)}\prod_{v\in R}(1-x^{g(v)})^{-1}$. Sum the 148 fractions, restore $1/(1-x^4)$, and clear the advertised denominator. The resulting numerator equals $P$ coefficient by coefficient as a polynomial. All geometric denominators have constant term one, so the rational identity gives equality as a formal power series.

One can regenerate the certificate with [make_certificate.py](make_certificate.py) and [verify.py](verify.py), using PyNormaliz 2.24. The latter also gives a separate calculation of the series by evaluating 23 disjoint polyhedra directly. The certificate verifier uses only the listed offsets and rays, and checks them against the original permutation action without calling Normaliz.
