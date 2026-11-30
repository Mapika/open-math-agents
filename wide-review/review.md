# Independent audit of the decimal reciprocal-Pisot gap at S(3,8)

30 November 2026. **PASS.** With $c=0.358434470241931315304764921308293085121898046$ and $\delta=10^{-45}$, no reciprocal of a Pisot number of any degree belongs to $[c-\delta,c+\delta]$. The reciprocal limits for every upper-rounding continuation from (3,8) fall in this interval after 104 common positive integer updates. The preceding 6,000-update result and this fixed explicit interval use the Dufresnoy–Pisot–Boyd integer Taylor coefficient method. The companion Salem argument supplies the separate recurrence implication. [Boyd's interval algorithm](https://doi.org/10.1090/S0025-5718-1978-0491587-8) · [Boyd's 1993 question](https://doi.org/10.1093/oso/9780198536680.003.0025)

## Strongest objection and resolution

The Schur function used by the search at the fixed point $c$ need only model the moving-pole series through degree 67. Applying a full Schur recursion could therefore appear to assume integrality beyond the available Taylor coefficients. To settle this, let $L=1+10^{-10}$, $g_p=\phi_p f$, and put $h=Hg_p/L$, with $H$ the degree-67 Taylor polynomial of $\phi_c/\phi_p$. Define the single meromorphic function $F=Lh/\phi_c$. Since $\phi_c(0)=c\ne0$ and the truncation residual is $O(z^{68})$, we have

$$F-f=\frac{(H-\phi_c/\phi_p)g_p}{\phi_c}=O(z^{68}).$$

Thus $F_0,\ldots,F_{67}$ are exactly the corresponding integers of the true $f$. The Schur transformation now applies to the actual Schur function $h$ at all stages. Every step through enumeration of $F_{67}$ uses only this integer prefix. The length-68 guard aborts immediately if such a prefix is ever reached. Since the run terminates with maximum length 67, no coefficient of $F$ of degree at least 68 was required. The initial transfer determinant has constant $cL$ and the initial radius $L/c$; the leading determinant identity $c^2R$ is preserved by each subsequent step.

For the discarded prefix $(1,0)$ the genuine-pole and Schwarz–Pick reasoning must be applied at the original $p$. Reciprocal cancellation forces each interior conjugate's reciprocal to be the unique outside conjugate, so an irreducible reciprocal Pisot polynomial here is quadratic and has integer trace $p+1/p$. The trace on the closed interval lies strictly between 3 and 4. Thus $f$ does have its simple pole. For the prefix in question, $g_p(0)=p$ and $g_p'(0)=p^2-1$. The disk automorphism $\phi_p$ is its own inverse, and Schwarz equality applied to $\phi_p\circ g_p$ gives the identity; then $g_p=\phi_p$ and $f=1$, contrary to the pole. This discard therefore remains valid even when $F$ has other poles or has no pole.

## Independent bounds and computation

The pole-perturbation identity follows by expanding the two products. On $|z|=1/3$, using $7/20<p,c<9/25$, the coefficient of $|c-p|$ in its bound is at most $(1+1/9)/((1-3/25)(7/20-1/3))=2500/33<100$. Both denominator factors are nonzero on the closed subdisk. Cauchy's bound therefore controls every coefficient of $H-1$ with $100\delta\,3^j$. The numerator $1-z^2$ yields a second proof using coefficients directly. In the formal series product of $(1-cz)^{-1}$ and $(p-z)^{-1}$ the terms through order 67 have nonnegative coefficients. For $l=c-\delta$, $u=c+\delta$, their sum is bounded by $(1-u)^{-1}\sum_{k=0}^{67} l^{-k-1}$. Multiplication by $1-z^2$ gives the bound

$$\|H-1\|_{\infty,\,|z|\le1}\le\frac{2\delta}{1-u}\frac{l^{-68}-1}{1-l}<9.699\cdot10^{-15}.$$

The independent checker compares this rational bound with $10^{-10}$ exactly. This ensures $h$ is Schur on the full unit disk, including all $p$ in the closed interval. Reciprocal-trace endpoints and the inequalities $l<u_{104}/(u_{105}+1)\le u_{104}/u_{105}<u$ are checked with rational arithmetic. The independent computation uses ordinary ceiling and verifies strict cross-product inequalities at each division, so all admissible rounding choices agree through $u_{105}$. For any continuation the ratios are nondecreasing from $8/3$, and their remaining increases sum to at most $3/(5u_{104})$. The verified interval encloses every reciprocal limit.

A separate positive-real Toeplitz moment computation uses the necessary inequalities from `../tree-review/review.md`. For the scaled function, $g_0=cF_0/L$ and, up to degree 67, $g_n=cF_n/L+c g_{n-1}-F_{n-1}/L$. Thus the affine moment slope is $cM_0^2/L$ for $M_0=1/(1-g_0)$. The program enumerates closed coefficient bounds, aborts on every undecided reflection parameter, and discards $(1,0)$ as justified above. It reports 69,393 nodes, including the empty root, with one prefix of length 67 and none at length 68. The submitted Schur program independently reproduced the total, depth and original log. This is an internal mathematical and computational review.

| File | SHA-256 |
|---|---|
| `wide/wide.md` | `d65d0d4c9b1fa11c55b5363b2efa37550a50a1315ff90268be7d4250a1251076` |
| `wide/wide.py` | `ecb8b456b71315f56f4906e7681a4676c45c4b40d30c04c29f64b8176046deeb` |
| `tree/certificate.py` | `69669e964131cbdb21a695d2b47c5ca9c71e91b9a9b6f6f8a756a63f7881097a` |
| `wide-review/independent.py` | `c57a14923c9af776aa8ebfd64e7af6eaa818c1ce67aed190e96631326466170e` |
| `wide-review/independent.log` | `bd2bf7e9c6d65fa69c10ac1b2d6d32aa3fb87dd3e31bc28507e4c668749ac267` |
