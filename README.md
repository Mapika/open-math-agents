# The order of Boyd’s floor Pisot sequence T(6,31)

Let $u_0=6$, $u_1=31$ and $u_{n+2}=\lfloor u_{n+1}^2/u_n\rfloor$. Put $M=6\,852\,224$ and $A(x)=6+x-x^2-x^4-x^{22}-x^{1130}-x^M$.

**Theorem.** The ordinary generating function of $(u_n)_{n\ge0}$ is $A(x)/(1+x-xA(x))$. Its least homogeneous linear recurrence order over the rationals is $M$, even allowing the recurrence to start at an arbitrary index. This is the formula and order David Boyd proposed on 12 August 2016. The index 6 in A275904 selects the initial pair. The index 0 here labels the seed 6 within that orbit. [Boyd's OEIS entry](https://oeis.org/A275904) · [Boyd's paper on generalized Pisot sequences](https://doi.org/10.1093/oso/9780198536680.003.0025)

## Verifying the recurrence

Write $c_n=[x^n]A(x)/(1+x-xA(x))$. The denominator has constant term one, so the coefficients are integers. The first two are 6 and 31. It suffices to prove $0\le c_{n+1}^2/c_n-c_{n+2}<1$ at every input $n$. The existing majorant gives positivity of $c_n$ and the strict upper inequality on the required range. For the lower inequality let $\gamma$ be the dominant reciprocal pole and put $d_n=2\gamma c_{n+1}-\gamma^2 c_n-c_{n+2}$. The exact identity
$$c_{n+1}^2/c_n-c_{n+2}=d_n+(c_{n+1}-\gamma c_n)^2/c_n$$
makes strict positivity of $d_n$ sufficient. [Majorant](https://github.com/Mapika/open-math-agents/blob/9a576d0102d683134348edd614f04aa4a66fb7b4/research/boyd-eventual-order/majorant.md)

| Input window start $n$ (inclusive) | Argument |
|---|---|
| $0$ through $68\,522\,237$ | [Certified agreement with the orbit through output $68\,522\,239$](https://github.com/Mapika/unsolved/blob/2d12326334ea038829c8cbed01cc6598a97386d2/prefix/prefix.md) |
| $68\,522\,238$ through $4\,799\,999\,999$ | New certificate below |
| $4\,800\,000\,000$ onward | [First tail interval](https://github.com/Mapika/unsolved/blob/2d12326334ea038829c8cbed01cc6598a97386d2/earlier/earlier.md), [second interval](https://github.com/Mapika/unsolved/blob/2d12326334ea038829c8cbed01cc6598a97386d2/middle/middle.md), [saddle bounds](https://github.com/Mapika/open-math-agents/blob/dc99e826fc235eb5f7d6f0f04c9169b9c00992b1/a6/saddle.md) and [infinite tail](https://github.com/Mapika/open-math-agents/blob/ab786af7288f452a894b431fa89e759f0bcad75e/research/boyd-floor-tail/phase.md) |

Here is the middle interval argument. Set $k=1+\lfloor(n+4)/M\rfloor$ and let $s$ be the remainder of $n+4$ modulo $M$. Then $11\le k\le701$ and $0\le s<M$. Put
$$ B(z)=5+z-z^{-1}-z^2-z^4-z^{22}-z^{1130}. $$
Write $P_{k,g}(s)$ for the Laurent coefficient at $s$ of $(1-gz)^2(1+z)B(z)^{-k}$ in the annulus containing $|z|=0.9$. Write $q$ for the short dominant reciprocal pole obtained by omitting $-x^M$ from $A$. The annular expansion separates $d_n$ into a short term and shifted coefficients. For the positive real weight $W=e^{us}b(u)^k$ specified on each tile, the aggregate bound is
$$ |W(d_n-P_{k,\gamma}(s)-P_{k+1,q}(s-M))|<10^{-100}. $$
This accounts for all omitted coefficients and the change of pole in the second term. [Uniform comparison and weight definition](comparison.md) · [Independent check](audit/comparison-review.md)

The positive-coefficient certificate covers every integer $s$ from $0$ through $M-1$ for each of the 691 orders. It verifies $WP_{k,\gamma}(s)>10^{-21}$ by contour sampling, with bounds for aliasing in both directions, sample construction and the normalized discrete Fourier transform. Of 22,406 tiles, 22,386 pass the binary64 bound directly. Directed complex interval arithmetic resolves the remaining 20. The neighboring coefficient $P_{k+1,q}(s-M)$ is positive by a separate residue calculation. At any negative offset the residue is a positive combination of coefficients from a finite Taylor expansion. All 245,350 required signs for orders 3 through 702 were verified. These two inequalities and the uniform error give $d_n>0$ throughout the middle interval. The table covers every input. Induction therefore gives $u_n=c_n$ for every $n$. [Positive coefficients](gap/positive.md) · [Transform error](fft/bound.md) · [Negative coefficients](gap/negative.md) · [Independent negative-coefficient check](audit/negative-review.md)

## Why the order is exactly 6,852,224

Let $D=1+x-xA$. A common divisor of $A$ and $D$ divides $D+xA=1+x$. Since $M$ and the four smaller exponents in the sum are even, $A(-1)=6-1-5=0$. Thus the gcd is $1+x$ up to a nonzero constant. The reduced denominator has degree $M$ and constant term one. Its reduced numerator has degree $M-1$, so coefficient extraction gives a homogeneous recurrence from the first length-$M$ window. Any eventual rational homogeneous recurrence with polynomial $Q$ would make $Q\sum_n u_n x^n$ a polynomial. Coprimality forces the reduced denominator to divide $Q$, giving the same lower bound even for eventual recurrences.
