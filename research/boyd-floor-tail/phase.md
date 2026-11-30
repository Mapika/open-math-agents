# The finite floor test ends by 500 billion

The coefficients of David Boyd's proposed generating function for $T(6,31)$ satisfy the nonlinear floor rule at every input index $n\ge500,000,000,000$. This sharpens the [absolute pole bound](poles.md) by retaining the relative phases of the dominant conjugate pairs. We use its definitions $M=6852224$, $q$, $\Delta=2(q-1)^2/(M+1156)$, $P_\eta$, $\phi_\eta$, and $v_{\eta,k}$. The powers and the formula were proposed by [Boyd](https://oeis.org/A275904); the lower endpoint of the remaining intermediate region comes from the earlier [two-block proof](https://github.com/Mapika/open-math-agents/blob/a6b4776234dac88a6d7cb98e7fc77e46f5407261/research/boyd-floor-order/second.md).

## Wider contour

The argument for near-unit poles in the companion note works out to logarithmic radius $4\cdot10^{-10}$. Here are explicit constants. Write $z=\eta e^v$, $v=\sigma+it$, $|t|\le\pi/2$. Suppose $0\le\sigma\le4\cdot10^{-10}$ and $|H(z)|<10^{-8}$. The radial transfer bound now gives each cosine deficit less than $0.0028$. Successively the exponents 2, 22 and 1130 force $|t|<0.04,0.0036,0.000074$. For the final implication note that $1130\cdot0.0036<3\pi/2$, so on the part beyond $\pi$ the cosine deficit is at least 1. On $|v|\le0.00009$ the logarithm branch has $|\phi_\eta'|<1500$. Taking logs yields integers $|k|\le81$. The disks of radius $10^{-7}$ about $2\pi i k/M$ support the same contraction and lie in the stated disk for $v$. Deleting intervals of radius $2\cdot10^{-14}$ about each of the 326 real parts of these fixed points leaves an outer contour with $\sigma_0\in[3,4]\cdot10^{-10}$ and $|H|\ge10^{-8}$.

For the enclosed poles with $k\ne0$, one has $\sigma>1.4\cdot10^{-13} k^2$. Indeed $\Re P_\eta(it)\ge1+0.498(1130t)^2$ and $|\Im P_\eta(it)|\ge1153|t|$, using the Taylor bounds from the companion note. Therefore $\Re\phi_\eta(it)\ge1260000 t^2$, $M|t|\ge6.14|k|$, and $(M+1500)\sigma\ge1260000t^2$. The residue weight bound per signed $k$, summed over $\eta$, is now $1.003\Delta$. This uses $|1-e^{-v}|<0.0001$ in the residue estimates. All constants are checked using rational arithmetic by the companion script.

## Compact two-variable check

Use $N=5\cdot10^{11},K=27$ for the range $1\le T=n/N\le2$. Use $N=10^{12},K=16$ for $1\le T\le5.5$. The remainder from $|k|>K$ after normalizing the centered second difference by $\Delta$ is below $10^{-18}$ and $10^{-16}$, respectively, by summing $2.006\exp(-1.4\cdot10^{-13}Nk^2)$. The contour integral after the two differences contributes less than $10^{-40}$ in these ranges. Every pole with $|k|\le K$ is inside the chosen contour, as the checker verifies directly for its fixed-point enclosure.

Put $\omega=\Im v_{1,1}$, $x=n\omega$ modulo $2\pi$ and $\epsilon=(-1)^n$. For $1\le k\le K$ put
$$
 u_{\eta,k}=N(v_{\eta,k}-ik\omega),\qquad
 A_{\eta,k}=\frac{(1+1/z)(q-1/z)^2}{z(Me^{Mv_{\eta,k}}-P_\eta'(v_{\eta,k}))\Delta},
 \quad z=\eta e^{v_{\eta,k}} .
$$
The normalized centered second difference, apart from the bounded tails, is
$$
 1+2\Re\sum_{\eta,k} \epsilon^{(1-\eta)/2} A_{\eta,k}
        \exp(-T u_{\eta,k}-ikx).
$$
The independent variables range over a compact rectangle. For each of the two parity choices, the exact expression is positive on the whole rectangle by the Arb ball certificate. Its certified lower bounds are $10^{-14}$ and $10^{-8}$ in the respective ranges. The computation encloses $q$ by bracketing the exact full root equation, and each complex fixed point by the fixed-point residual divided by $1-1500/M$. The high-precision midpoint iteration gives initial guesses only.

On each rectangular box centered at $(T_0,x_0)$, use joint Taylor degree $d$ for each exponential. For half-widths $h_T,h_x$, the mode remainder is at most its center magnitude times $e^L L^{d+1}/(d+1)!$, $L=|u|h_T+kh_x$. The checker adds the Taylor coefficients across modes before bounding each nonconstant coefficient by its absolute value. This retains the cancellations near the minimum. The lower range uses $d=10$ and $80\times320$ equal boxes. The upper range uses $d=6$ and $100\times112$ equal boxes. No discretization of the free variables is assumed.

Subtracting the tail bounds preserves strict positivity. For the upper floor inequality the sum of absolute mode weights, including those omitted, is less than $7\Delta$: use $\sum_{k\ge1}e^{-0.07k^2}<\int_0^\infty e^{-0.07x^2}\,dx<3.36$ together with the factor 2.006. Thus the centered second difference is below $8\Delta+49\cdot10^{-23}<10^{-4}$. The first-difference contributions are at most a quarter of the corresponding mode bounds because $|q-1/z|>4$. Its total magnitude, including the constant-pole term and contour error, is below $10^{-4}$. As $c_n\ge1$, the nonlinear square correction is below $10^{-8}$. The resulting floor defect is strictly between 0 and 1. The companion note handles every $n\ge5.5\cdot10^{12}$.

Run python3 phase_bounds.py, python3 phasecert.py lower, and python3 phasecert.py upper with python-flint installed. The checker uses Arb/Acb real and complex balls at 186-bit precision. Assertions must be enabled.
