# The main Laurent coefficient on the finite gap

Let $M=6\,852\,224$, $E=\{2,4,22,1130\}$, $B=5+z-z^{-1}-\sum_{e\in E} z^e$, $U_g=(1-gz)^2(1+z)$ and $b(u)=5-|e^u-e^{-u}|-\sum_{e\in E}e^{eu}$. Write $P_{k,g}(s)$ for the Laurent coefficient at $s$ on $|z|=.9$. The full reciprocal pole $\gamma$ and the short reciprocal pole $q$ satisfy $5<\gamma<q<5.17$ and $q-\gamma<2\,5^{-M}$ by the short-pole comparison in the packet expansion. For every $11\le k\le701$ and $0\le s<M$ the tile in `all.tiles` containing $(k,s)$ supplies a real $u$ such that
$$
e^{us}b(u)^kP_{k,\gamma}(s)>10^{-21}.
$$
The 22,406 tiles cover all 4,734,886,784 pairs.

## Fourier coefficients and aliasing

The seven integer fields are $k,l,h,I,N,I_-,I_+$. Write $u=I/10^{12}$ and $v_\pm=I_\pm/10^{12}$. With $r=e^u$, $\omega=e^{2\pi i/N}$ define the exact sample
$$F_j=U_\gamma(r\omega^j)\big(b(u)/B(r\omega^j)\big)^k.$$
The real part of $B$ on any circle of log-radius $t$ is at least $b(t)$. The function $b$ is concave since $2|\sinh t|$ and the exponentials are convex. Its positivity at $v_-,u,v_+$ and $\log .9$ therefore proves that all four radii lie in one pole-free closed annulus. At $\log .9$ the elementary bound is $b(\log .9)>1$. Thus the normalized negative-sign DFT at index $s\bmod N$ is the absolutely convergent sum of $e^{u(s+jN)}b(u)^kP_{k,\gamma}(s+jN)$ over all integers $j$. For $s\in[l,h]$ each of the two alias tails is at most
$$150(b(u)/b(v))^k\,e^{-(v-u)d}/(1-e^{-|v-u|N}),$$
using $(v,d)=(v_+,l+N)$ or $(v_-,h-N)$. This follows from Cauchy's bound on $e^v$ and a geometric sum, since $|U_\gamma|\le(1+5.17e^{.00061})^2(1+e^{.00061})<150$. The interval checker `prepare.py` proves that each tail is smaller than $10^{-22}$ for each row and checks all the scalar bounds below.

## Enclosing the sample calculation

Use $\epsilon=2^{-53}$ and $t=2^{-1074}$ for binary64 round-to-nearest. For real arithmetic with gradual underflow the absolute error of one operation is at most $\epsilon$ times its exact result's magnitude plus $t$. All magnitudes below use the complex Euclidean norm unless explicitly labeled $|z|_1=|\Re z|+|\Im z|$. From the standard product expansion, a binary64 complex multiply computed by four products and two sums (or by the fused operations in `cmul`) incurs error at most $3\epsilon|a||b|+5t$. A derivation from componentwise Cauchy–Schwarz is in the accompanying FFT proof (`fft/bound.md`).

1. The positive-sign root table splits each 28-bit argument into two 14-bit pieces. Each factor component is within $2^{-52}$ of its correct value, as checked by Arb. One complex product incurs total complex error $<2^{-49}$, as detailed in the FFT proof. Integer wraparound in the power-table indices preserves their low 28 bits. The stored radius, $r-r^{-1}$, $r+r^{-1}$, the four powers $r^e$, and $b_D$ approximating $b=b(u)$ each differ from the correct scalar by $<2^{-47}$. Furthermore $b>2^{-13}$. The binary64 constant $q_D$ in the kernel differs from $q$ by $<2^{-48}$ by bracketing the simple short root of $x-5-x^{-1}+\sum_{e\in E}x^{-e}$; this function is strictly increasing on $[5,5.17]$ since $\sum_{e\in E}e\,5^{-e-1}<1$. Thus $|q_D-\gamma|<2^{-47}$.
2. On these circles $r<1.001$, $r>e^{-1.6}$, $|r-r^{-1}|<5$, $r+r^{-1}<6$, and $\sum r^e<5$. The kernel forms the real and imaginary parts of $B$ using five weighted trigonometric components each. In either component the input error before the arithmetic is at most $5\cdot2^{-47}(1+2^{-49})+11\cdot2^{-49}$. The partial sums have magnitude $<17$, so even permitting five rounded multiplies and five additions, each with absolute error $<18\epsilon$, increases this by at most $180\epsilon$. The complex denominator error is therefore $<2^{-41}$. Write $w=b/B$, so $|w|\le1$ and $|w|\ge b/25$. To form $\widetilde w$, `input` evaluates $b_D\overline{B_D}/|B_D|^2$ using two squares, their positive sum, division, and component multiplications. For a fixed $B_D$ the relative complex error is $<2^{-46}$: in the sum of squares its component errors add with the weights of the squares, and $|B_D|>2^{-14}$ makes underflow terms negligible even after division. The two rounded scalar products to form the final components add at most $\epsilon$ in relative norm plus $2t/|w|$. Combining with the perturbations in $b,B$ and $|B|\ge b$ gives
$$|\widetilde w-w|\le (2^{-39}/b_D)|w|.$$
3. The kernel powers $\widetilde w$ by squaring. Expanding its multiplication tree counts $k$ original leaves and $k-1$ products (multiplications by the complex unit are exact). Each rounded product can be written as $ab(1+\theta)+d$ with $|\theta|\le3\epsilon$ and $|d|\le5t$. With all $d=0$ the relative discrepancy from $w^k$ is at most $(1+2^{-39}/b_D)^k(1+3\epsilon)^{k-1}-1$. The inverse comparison against the computed powered magnitude costs at most this bound divided by one minus the bound. Values remain below 2 throughout, because the relative bound on all subtrees is $<2\cdot10^{-5}$. Restoring the additive terms costs $<2^{-1000}$: the executed chain has fewer than 20 multiplication stages, and perturbing two operands of magnitude $<2$ by at most $D<10^{-3}$ costs $<5D+5t$ per stage. Hence the computed power $V_j$ satisfies
$$|w^k-V_j|\le(k2^{-37}/b_D)|V_j|+2^{-980}.$$
4. The stored argument after multiplying the radius by the unit-root approximation differs from $r\omega^j$ by $<2^{-46}$. The factor $1-q_Dz$ computed in the kernel differs from its exact counterpart by $<2^{-43}$, and the factor $1+z$ by $<2^{-45}$. Their magnitudes are below 7 and 2.01, respectively. Expanding the differences of their product, including the two rounded complex multiplications, gives $|\widetilde U-U_\gamma|<2^{-37}$. For example, the input-perturbation contribution is at most $2(7)(2.01)2^{-43}+49\,2^{-45}$, and the multiplication errors contribute $<2\cdot(3\epsilon)(7^2)(2.01)+20t$.
5. The final rounded sample $X_j=\mathrm{fl}(V_j\widetilde U)$ therefore satisfies
$$|F_j-X_j|\le(k2^{-36}/b_D)|X_j|_1+2^{-35}|V_j|_1+2^{-950}.$$
Indeed first write $w^k U_\gamma-V_j\widetilde U=(w^k-V_j)\widetilde U + w^k(U_\gamma-\widetilde U)$. Apply step 3 to the first summand so its leading bound scales with $|V_j\widetilde U|$. For the second summand use $|w^k|\le(1+k2^{-37}/b_D)|V_j|+2^{-980}$. Replacing $|V_j\widetilde U|$ by $|X_j|_1$ with its final multiplication error fits the displayed constants. The absolute terms cover underflow and $|\widetilde U|<150$.

## Transform, acceptance, and exact-interval fallback

The explicit normalized radix-two butterfly in `fft.cuh` transforms the bit-reversed array $X$. Its forward error for each coefficient is at most $2^{-43}\operatorname{mean}|X|_1+2^{-990}$ by the independent butterfly proof. The triangle inequality adds the average of the step-5 sample errors. The two recorded quantities $L=2\operatorname{fl}(\sum |X_j|_1)/N$ and $H=2\operatorname{fl}(\sum |V_j|_1)/N$ majorize the respective means: every summand is nonnegative, addition has relative error at most $\epsilon$ (sums of subnormals are exactly representable if subnormal), and at most $2^{19}+16$ additions occur on any summation path. For completeness, if the final division by the power $N$ underflows, the same inequalities hold with additive $2^{-1073}$, absorbed in the error allowance.

Put $m=\log_2N$. The GPU checker visits every requested index in each tile. It accepts if the smallest computed real output is strictly greater than twice
$$E=(2^{-40}(1+m)+k2^{-36}/b_D)L+2^{-35}H+10^{-21}.$$
In forming $E$ the positive floating expressions incur relative error $<2^{-47}$ (and negligible underflow); the doubled margin exceeds all the enclosed sample, FFT and two alias errors while retaining the asserted $10^{-21}$ lower bound. Equivalently write $E=A+10^{-21}$ with nonnegative numeric error majorant $A$, so that twice even $(1-2^{-47})E$ exceeds $A+2\cdot10^{-22}+10^{-21}$.

The 20 tiles that do not clear this test are recomputed by `replay.py` at 120-bit precision. It validates complete coverage and every individual reroute against the GPU logs and the integer tile file. It encloses $q$ by interval bisection and pads by $2^{-110}>q-\gamma$, constructs all samples with interval arithmetic, and takes the ordinary negative-sign Acb DFT divided by $N$. Every real lower endpoint on each of the 20 tiles is greater than $2\cdot10^{-21}$, leaving the claimed bound after aliasing. Reordered output lines reflect independent worker scheduling.

## Reproduction

Use python-flint 0.8.0 with assertions enabled and CUDA 13.0 with default correctly rounded binary64 division, without fast-math. Use the supplied integer tile file as input. Optionally regenerate it with `g++ -O3 tiles.cpp -o tiles && ./tiles 11 701 > regenerated.tiles`; the proposal routine uses ordinary floating heuristics, whereas every proposed row is separately certified by `prepare.py`.

```sh
python3 prepare.py roots
python3 prepare.py all.tiles all.bin
nvcc -O3 -arch=sm_100 check.cu -o check
./check 5 11 355 all.bin > run-a.log
./check 7 356 701 all.bin > run-b.log
python3 replay.py
```

The device ordinals are adjustable. Exit code 1 from a device sweep means one or more tiles require the interval path. The final Python command checks that both sweeps finished and discharges every reroute. The runs recorded here evaluated 37,989,957,120 spectral nodes. The first run covered 9,231 tiles (20 reroutes), the second 13,175 (zero reroutes).
