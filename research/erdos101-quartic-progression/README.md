# Four-point lines on quartic graphs over an arithmetic progression

**STATUS: PARTIAL.** Let M(N) be the largest number of four-point lines in the graph of a real polynomial of degree exactly four, sampled at N consecutive terms of a real arithmetic progression with nonzero difference. For every sufficiently large N and every fixed ε>0,

$$
 cN\log\log N\le M(N)\le C_\varepsilon N^{1+\varepsilon}.
$$

The lower bound holds at every sufficiently large size. The polynomial may depend on N. No five points of any such graph are collinear. This is a restricted family in [Erdős 101](https://www.erdosproblems.com/101). Solymosi and Stojaković give much larger constructions for unrestricted point sets in [Many collinear k-tuples with no k+1 collinear points](https://arxiv.org/abs/1107.0327).

## The uniform upper bound

An affine change of horizontal scale and origin takes the abscissas to 0 through N−1. Divide the vertical coordinates by the new leading coefficient and subtract an affine function of x. The resulting polynomial is x⁴−s x³+t x² for real s,t. A vertical line contains at most one point. If a nonvertical line meets the graph at four different abscissas a,b,c,d, its slope and intercept affect only the two lowest coefficients. Thus the abscissas have sum s and second elementary symmetric sum t. Conversely those two conditions on a distinct quadruple give a unique such line by subtracting the monic product of the four linear factors. If there is a line, s,t are integers.

The classical fixed-sum transformation and its inverse appear in equations (4)–(6) of [Goldmakher and Pollack, Refinements of Lagrange’s four-square theorem](https://pollack.uga.edu/4squares-arxiv.pdf), who trace the forward implication to Cauchy. Here we impose the distinct-root and interval conditions needed to count geometric lines. For an ordering of the quadruple put

$$
 U=a+b-c-d,\quad V=a-b+c-d,\quad W=a-b-c+d.
$$

The transform from (a,b,c,d) to (s,U,V,W) is injective because its matrix times its transpose is 4I. Moreover

$$
 U^2+V^2+W^2=4(a^2+b^2+c^2+d^2)-s^2=3s^2-8t=:D.
$$

Each absolute coordinate is at most 2(N−1), and D is positive for distinct roots. If r₃(D) counts ordered signed representations as three integer squares, the line count is at most r₃(D)/24, with D≤12(N−1)². The classical estimate $r_3(D)\ll_\delta D^{1/2+\delta}$ follows by fixing one coordinate and applying Jacobi's two-square bound r₂(k)≤4τ(k) for k>0 and the divisor bound $\tau(k)\ll_\delta k^\delta$. The at most two terms with k=0 contribute at most two. Taking δ=ε/2 proves the result.

## A quartic with an exact sphere count

For an integer m≥1 use the polynomial f(x)=x⁴−2m x² and all integers |x|≤⌊√(3m)⌋. Its four-point lines are counted by

$$
 \frac{1}{24}\#\{(u,v,w)\in\mathbb Z^3:u^2+v^2+w^2=m,\ |u|,|v|,|w|\text{ pairwise distinct}\}.
$$

In fact the ordered roots associated to a sphere point are

$$
 a=u+v+w,\quad b=u-v-w,\quad c=-u+v-w,\quad d=-u-v+w.
$$

They satisfy the interval bound by Cauchy–Schwarz and have sum zero and second elementary symmetric sum −2m. Their six differences are twice the six sums and differences of pairs from u,v,w, up to sign. Conversely the four integer abscissas of a four-point line have sum of squares 4m. Reduction modulo four implies that all four have the same parity. Thus (a+b)/2, (a+c)/2, (a+d)/2 recover integer sphere coordinates. Every line has exactly 24 ordered root lists.

At most O(√m) sphere points have repeated absolute values. For each of six equations such as u=v or u=−v, there are at most 2⌊√m⌋+1 choices for u and two choices for the remaining coordinate. This crude bound suffices here.

## A superlinear lower bound at every size

For odd q, the Hurwitz three-square formula gives

$$
 r_3(q^2)=6\prod_{p^e\parallel q}\left(p^e+
       (1-\chi_{-4}(p))(1+p+\cdots+p^{e-1})\right).
$$

This is the square case of [Hirschhorn and Sellers, On representations of a number as a sum of three squares](https://www.d.umn.edu/~jsellers/p8.pdf). In particular,

$$
 r_3(q^2)\ge6q\prod_{p\mid q,\ p\equiv3\ (4)}(1+2/p).
$$

To fit every large N, let y=c₀ log N with c₀>0 sufficiently small and let P be the product of the primes up to y congruent to 3 mod 4. Chebyshev's bound on the sum of log p gives P≤√N for all sufficiently large N. Choose an odd multiple q of the odd integer P in [N/8,N/5]. This is possible because the gap between such multiples is 2P. By the Mertens theorem for primes in the progression 3 modulo 4, the logarithm of the displayed product over p≤y is log log y+O(1), so the product is bounded below by a positive constant times log y. An account of this arithmetic-progression estimate is [Williams, Mertens' theorem for arithmetic progressions](https://people.math.carleton.ca/~williams/papers/pdf/057.pdf). The extreme-value theorem of [Filaseta, Klein and Sabuncu](https://arxiv.org/abs/2412.01988) is a related benchmark for general radii.

Apply the exact count with m=q². The discarded sphere points number O(q), whereas r₃(q²)≫q log y. The interval used has at most 2√3 q+1≤N terms for large N. Extend it to N consecutive integers. Every old four-point line persists since subtracting a line leaves a polynomial of degree four. This proves the lower bound.

## Reproduction

Run `python3 check.py` in this directory. The finite comparisons use integer incidence tests directly on the original point set and a separate sphere enumeration. The estimates for unbounded N follow from the argument above.
