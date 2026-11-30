# A tilted coefficient estimate for Boyd's floor sequence

Let $M=6852224$, $E=\{2,4,22,1130\}$ and $B(z)=5+z-z^{-1}-\sum_E z^e$. The coefficients $c_n$ of David Boyd's proposed generating function for $T(6,31)$ obey the floor recurrence for every $69\,000\,000\,000\le n\le500\,000\,000\,000$. Combined with the preceding late-window theorem this removes the entire range above 69 billion. We use the previous proofs of the upper floor inequality, the dominant-pole location and the short-denominator gap. Here $q\in(5,5.17)$ denotes the **full** dominant reciprocal pole. All decimal constants below are rational bounds. The companion certificate uses directed Arb enclosures.

Write $A=6+z-\sum_E z^e$, $D=1+z-zA=-zB$. The full model uses $A_*=A-z^M$, $D_*=D+z^{M+1}$. On radius $.9$ one has the absolutely convergent expansion
$$
 A_*/D_*=A/D-\frac{z^M(1+z)}{z^2 B^2}\sum_{h\ge0}(z^M/B)^h .
$$
Indeed $\Re B\ge5-|.9-1/.9|-\sum .9^e>1$. The pole inside $.9$ of the full quotient is canceled by $(1-qz)^2$. Therefore $2q c_{n+1}-q^2c_n-c_{n+2}$ is the negative annular coefficient of $(1-qz)^2A/D$ of degree $n+2$, plus the sum of packets
$$
 C_k(s)=[z^s]_{\rm ann}\,U(z)B(z)^{-k},\quad
 U(z)=(1-qz)^2(1+z),\quad
 k\ge2,\quad s=m-kM,\quad m=n+4+M .
$$
The short term has magnitude $<10^7(1.000605424862)^{-n}$ by deformation to that radius (the preceding short-denominator bound is $|D|>10^{-4}$ there). The individual packet contours may be moved independently to any $r=e^u$, $-.00028\le u\le.00015$. There are no $B$ zeros between $.9$ and these circles, since the only zero of $D$ up to the short-denominator radius lies inside $.9$.

Put $b_\eta(v)=5+\eta(e^v-e^{-v})-\sum_E e^{ev}$ for $\eta=\pm1$, write $b=b_+$, $\mu=-(\log b)'$, $V=\mu'$, $D_c=M+1156$, and $d=m-kD_c=s-1156k$. Here $\mu(0)=1156$. We first show that for $k\ge10000$, $|d|\le.65M$ the equation $\mu(u)=s/k$ has a unique solution in our interval and
$$
 C_k(s)>.4\,\frac{U(r)e^{-us}b(u)^{-k}}{\sqrt{2\pi k V(u)}}. \tag{1}
$$
In the entire interval $1160000<V<4700000$ and $.81<b_\eta<1.28$. The asserted saddle exists by the endpoint bounds on $\mu$ in the certificate.

Divide the Cauchy integral on each half-circle $z=\eta r e^{it}$, $|t|\le\pi/2$, by the scale on the right of (1) without $.4$. Let $v=t\sqrt{kV}$. The normalized integral is the integral with measure $dv/\sqrt{2\pi}$ of
$$
 \eta^{-s}\frac{U(\eta re^{it})}{U(r)}
 \left(\frac{b(u)}{b_\eta(u+it)}\right)^k e^{-ist}.
$$
For $|t|\le h=.0005$, both signs satisfy $|b_\eta(u+it)|/b_\eta(u)\ge\exp(.21 Vt^2)$. In detail,
$$
 \Re b_\eta(u+it)\ge b_\eta(u)+wt^2/2,\qquad
 |\Im b_\eta(u+it)|\ge l|t|,
$$
where $w=\sum e^2 e^{eu}(1-e^2h^2/12)-|e^u-e^{-u}|$ and $l=\sum e e^{eu}(1-e^2h^2/6)-e^u-e^{-u}$. These follow from the elementary cosine and sine Taylor bounds. Both constants are positive. With $Z=w/b_\eta+l^2/b_\eta^2$, the log modulus ratio is at least $Zt^2/[2(1+Zh^2)]$.

For $h\le |t|\le\pi/2$, the real part ratio alone exceeds $1.0035$. Use the individual cosine deficits at exponents $1130$, $22$, and $2$ on the respective intervals $[h,.005]$, $[.005,.07]$, $[.07,\pi/2]$. Subtract at most $.0012$ for the odd terms. The certificate checks the endpoint deficits using monotonicity on either side of $\pi$. Consequently the normalized absolute contribution of all large arcs is at most
$$
 2.26(1+H)\pi\sqrt{kV/(2\pi)}\,(1.0035)^{-k},\qquad
 H=(b(u)/b_-(u))^k,
$$
using $|U(z)|/U(r)<2.26$. This expression decreases in $k\ge10000$ when $H$ and $V$ are replaced by fixed upper bounds.

On the central positive arc $|v|\le3$, Taylor's formula for the analytic logarithm gives a normalized exponential relative to $e^{-v^2/2}$ within $\exp(2.4\cdot27/(6\sqrt{k}))-1$ of one. The linear term cancels at the saddle. The checker bounds $|(\log b)'''(u+it)|<2.4V^{3/2}$ over this whole arc, obtaining the derivatives by the quotient rule. It splits the real $u$ interval into 430 cells and uses complex intervals for $t$. Nonvanishing follows also from the small-angle real-part bound. On $|t|\le h$ we have $|U(re^{it})/U(r)-1|\le4|t|$ by differentiation of the three factors. Thus the real part on the core is at least $.88 e^{-v^2/2}$, integrating to more than $.87$. The remaining positive small arc contributes in absolute value less than $.10$, by $1.003\int_{|v|\ge3} e^{-.21v^2}dv/\sqrt{2\pi}$ and the elementary Gaussian tail bound.

On the negative small arc,
$$
 |U(-re^{it})|/U(r)\le1.13(|r-1|+r|t|).
$$
Hence its normalized integral has magnitude at most
$$
 1.13 H\left(\frac{|r-1|}{\sqrt{.42}}+
       \frac{r}{\sqrt{2\pi}\cdot.21\sqrt{kV}}\right).
$$
For $u\le0$, $H\le1$. For $u>0$ the elementary bound $\log(b/b_-)\le4\sinh(u)/b_-$ gives $\log H\le.00000154 d$. Indeed
$$
 b(u)(\mu(u)-1156)=
 \sum(e+1156)(e^{eu}-1)-1157(e^u-1)+1155(e^{-u}-1).
$$
After division by $u$, its right side is at least $\sum e(e+1156)-1157e^{.00015}-1155$ and $b_-/b>.999$. Thus $H<960$. At a positive tilt $|r-1|<.000151$, at a negative tilt $|r-1|<.000281$. The negative small arc costs under $.28$ and all the large arcs under $.001$. Subtracting these from the positive arc bounds proves (1).

We also require an absolute bound without a saddle constraint. Let $k_0$ be the nearest integer to $m/D_c$. For $|k-k_0|\le2$ and $u=\pm t/k_0$, $1\le t\le1.5$, the integral of the absolute Cauchy integrand (including the coefficient weight) is at most
$$
 5\,\frac{U(r)e^{-us}b(u)^{-k}}{\sqrt{2\pi kV(u)}}. \tag{2}
$$
Indeed $10010<k_0<73100$ and $H<1700$ by $b_->.81$. The full positive small arc costs at most $1.003/\sqrt{.42}$; the negative one costs less than 1 and the other arcs less than $.001$. No choice of the phase is needed for (2).

The good packet indices $|d|\le.65M$ are consecutive and number one or two. They include $k_0$. If only one is good then $|d_0|\le.351M$ for the nearest and both adjacent exterior packets satisfy $|d|\ge.65M$. If two are good the corresponding bounds are $.501M$ and $1.3M$ respectively, by spacing $D_c$. For each of the two infinite or truncated exterior strings use a common contour $u=t/k_0$ on the left, $u=-t/k_0$ on the right. The absolute integrand at each outward step decreases by a factor $<1/2$ pointwise: the ratios are $e^{-Mu}|B|$ on the left and $e^{Mu}/|B|$ on the right, with $|B|<12$, $|B|>.81$ and $M/k_0>93$. Therefore (2) at the closest edge multiplied by two bounds each entire string.

Here is the quantitative comparison. On a hundred-integer bin $l\le k_0\le h_0=l+100$, write $(L,F)=(.351,.65)$ or $(.501,1.3)$ as appropriate. Let $V_{\min}$ be a lower bound over all real saddles with $|\mu(u)-1156|\le LM/l$. This includes the whole path between zero and the nearest saddle. Then the nearest exponent is
$$
 -u s_0-k_0\log b(u)\ \ge\ - (LM)^2/(2k_0 V_{\min}).
$$
For example this follows by integrating the inverse of $\mu$ from $1156$ to $s_0/k_0$, since its derivative is at most $1/V_{\min}$. At an exterior edge, real Taylor expansion on the contour $|u|=t/k_0$ gives exponent at most
$$
 [-FMt+(1+2/l)V_{\max}t^2/2]/k_0
$$
with $V_{\max}$ an upper bound on $|u|\le t/l$. On each bin the verifier finds $t\in\{1,1.2,1.4,1.5\}$ such that
$$
 FMt-(1+2/l)V_{\max}t^2/2-(LM)^2/(2V_{\min})>30h_0.
$$
It obtains the variance bounds from all intersecting cells of the same rigorously enclosed grid. With $31<U(r)<36$ and the earlier global variance bounds, the sum of both exterior absolute contributions is less than $.001$ times the lower bound in (1) for the nearest packet. That packet alone exceeds $e^{-600}$, using $|d_0|\le.501M$, $k_0>10010$ and the global variance bounds. The short term is less than $e^{-1000}$. The full centered difference is therefore positive. The known upper floor inequality and $c_n\ge1$ now give the stated result, since the uncentered floor defect adds $(c_{n+1}-qc_n)^2/c_n$.
