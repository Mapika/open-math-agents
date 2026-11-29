# A finite certificate for the four fixed-point series

This is a second exact evaluation of the lattice sums in `exact.md`. It can replace the use of an inhomogeneous Hilbert-series evaluator. The finite cutoff is derived from the inequalities.

**Degree bound.** Homogenize each disjoint system in the five variables $(n,h,x,j,y)$ with a sixth variable $z\ge0$. Its integer points at height $z=1$ are precisely the lattice points being summed, with generating weight $t^n$. Every resulting cone is pointed: the defining bounds show that $n=z=0$ forces $h=x=j=y=0$, and $n,z\ge0$. A nonzero ray at zero height has positive degree $n$. A primitive extreme ray is the nonzero integral cofactor vector of five independent active rows, divided by their gcd, with its sign chosen to satisfy all inequalities. This enumeration also covers cones of smaller dimension by including independent normals of the linear span. Considering all such choices of rows gives the following common bounds across all identity and reflection systems from both boundary types: the possible primitive degrees at height zero are $1,2,3,5$; at positive height $n/z\le5$.

Here is the degree consequence with $L=30$. Triangulate each cone by its existing extreme rays, for example by pulling its ray section. The indicator of the whole cone is an integral combination of indicators of closed simplicial cones and their faces: use inclusion-exclusion over the maximal cones of a triangulation. In any such simplex, decompose every lattice point uniquely into its point in the half-open fundamental parallelepiped and nonnegative integer multiples of the primitive rays. At height one the total contribution to $n$ from all positive-height rays (fractional and integer parts together) is at most 5, because the positive contributions to height sum to one. If there are $r$ zero-height rays, their fractional parts contribute at most the sum of their degrees $d_i$, and their unrestricted integer multiples contribute the denominator $\prod_i(1-t^{d_i})$. Necessarily $r\le5$. After multiplication by $(1-t^{30})^5$, the degree is bounded by
$$
5+\sum_i d_i+\sum_i(30-d_i)+30(5-r)=155 .
$$
A simplex without a positive-height ray contributes nothing at height one. Hence the sum of the original **arbitrary-filling** counts has denominator dividing $(1-t^{30})^5$ and cleared numerator of degree at most 155. Removing one all-hexagon layer multiplies each series by $1-t$, giving at most 156. The four claimed canonical fixed series in `exact.md` have the same denominator bound, with cleared numerator degree less than 156, by direct inspection. It suffices to compare the 157 coefficients of degrees 0 through 156.

**Replay.** With `series.py` present, run

```sh
g++ -std=c++17 -O3 -fsanitize=undefined rays.cpp -o rays
g++ -std=c++17 -O3 -fsanitize=undefined finite.cpp -o finite
uv run --no-project --with sympy --with PyNormaliz boundary_check.py
```

The Python driver uses only the affine inequality constructor from `series.py` and does not call any polyhedral or symbolic algebra methods. `rays.cpp` checks all five-row minors by integer Bareiss elimination and independently tests both signs of each candidate against every row. Each input has coefficients of absolute value at most 5, so Hadamard's bound on $k\times k$ minors is $(5\sqrt{k})^k$. Even products of the two $(k+1)$-minors occurring in Bareiss numerators fit a signed 64-bit integer for $k+1\le4$; the algorithm forms the final order-five determinant from order-four minors. `finite.cpp` sums all permitted offsets in the two-pentagon construction directly as an inclusive integer interval, and counts the three reflection cases separately. It checks the canonical identity counts against $\lfloor(2n(n+e)^2+1)/3\rfloor$; summing this expression by residues modulo three gives the displayed identity series. The reflection oracle expands its displayed rational function using $1/B=(1-t)/[(1-t^2)^2(1-t^3)]$. Independently, the program checks all four series through 160. Both methods therefore evaluate the same full generating functions exactly without extrapolation.
