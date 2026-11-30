# The neighboring packet on every negative offset

Put $D=1-5z-z^2+z^3+z^5+z^{23}+z^{1131}$, let $p=1/q$ be its unique zero inside the annular contour $|z|=.9$, and write $R(z)=D(z)/(1-qz)$. The short-pole bound supplies simplicity. Use $B=-D/z=(qz-1)R/z$. For $3\le k\le702$ and any integer $l\ge0$, the Laurent coefficient at $-l$ of $(1-qz)^2(1+z)B(z)^{-k}$ on that contour is strictly positive.

Indeed the integrand for its Cauchy coefficient is exactly
$$q^{2-k}\frac{z^{k+l-1}(1+z)}{(z-p)^{k-2}R(z)^k}.$$
There is no pole at zero or elsewhere inside the contour except $p$. Set $Z=p+x$. The residue is
$$q^{2-k}[x^{k-3}] Z^{l+2}\,G_k(x),\qquad
G_k(x)=Z^{k-3}(1+Z)/R(Z)^k.$$
The coefficients of $Z^{l+2}$ are nonnegative and its constant coefficient is positive. For each of the 700 values of $k$ the attached checker verifies that all coefficients of $G_k$ of degrees 0 through $k-3$ are strictly positive. It uses $G_3=(1+Z)/R(Z)^3$ and $G_{k+1}=ZG_k/R(Z)$. One common real interval for $p$ comes from dyadic bisection, with strict signs. The Taylor coefficients follow directly from the removable zero:
$$[x^j]R(p+x)=-p\sum_{d>j}[z^d]D(z)\binom d{j+1}p^{d-j-1}.$$
All operations are outward-rounded in Arb, including the division of power series. The pole replaced by $q$ is the short pole; the aggregate proof separately accounts for the numerator using the full pole $\gamma$. The proof covers infinitely many offsets without using a cutoff for $l$.

Run `python3 negative.py` with python-flint and assertions enabled.
