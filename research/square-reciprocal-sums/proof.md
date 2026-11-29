# Square partial sums of reciprocal squares

For a positive integer $n$, put $H(n)=\sum_{k=1}^n1/k^2$. Then $H(n)$ is a rational square if and only if $n=1$ or $n=3$.

## A prime that detects a nonsquare

Take a prime $p>5$ with $2p\le n<3p$ and $p\equiv2\pmod5$. The only multiples of $p$ among the indices are $p$ and $2p$. Multiplication by $4p^2$ makes the whole sum integral at $p$, and reduction in $\mathbf F_p$ gives
$$
 4p^2 H(n)\equiv 4+1=5\pmod p.
$$
Indeed each other term has denominator prime to $p$ and numerator divisible by $p$. If $H(n)=r^2$ for $r\in\mathbf Q$, then $4p^2H(n)=(2pr)^2$. A rational number with $p$-integral square is itself $p$-integral (use a reduced fraction), so its square reduces to a square modulo $p$. Quadratic reciprocity gives $(5/p)=(p/5)=(2/5)=-1$, a contradiction.

## Covering every sufficiently large index

Write $\theta(x)=\sum_{p\le x,\ p\equiv2\bmod5}\log p$. By Bennett, Martin, O’Bryant and Rechnitzer, Theorem 1.2, for $x\ge8\cdot10^9$ we have $|\theta(x)-x/4|<x/(160\log x)<x/160$. For $n\ge24\cdot10^9$ both $x=n/3$ and $y=n/2$ are in this range. Thus
$$
\theta(y)-\theta(x)>\frac{y-x}{4}-\frac{x+y}{160}
=\frac{7n}{192}>0.
$$
A prime $p\equiv2\pmod5$ therefore lies in $(n/3,n/2]$. These open and closed endpoints give precisely the two multiples needed above. [Explicit bounds for primes in arithmetic progressions](https://personal.math.ubc.ca/~bennett/BeMaObRe-IJM-2018.pdf)

## Finite certificate

The following 49 primes give overlapping integer intervals $[2p,3p-1]$ covering every $101\le n<24\cdot10^9$:
```
47 67 97 137 197 277 397 587 877 1307 1907 2857 4217
6317 9467 14197 21277 31907 47857 71777 107647 161407
242057 363067 544517 816667 1224967 1837427 2756107
4134107 6201067 9301577 13952357 20928527 31392667
47088947 70633397 105950087 158925047 238387507 357581167
536371747 804557557 1206836317 1810254227 2715381167
4073071637 6109607447 9164411117
```
For each value check its residue and trial-divide through its integer square root. The first interval contains 101. At each successive step check $2p_{i+1}\le3p_i$, which rules out any omitted integer at the join. The final right endpoint is 27,493,233,350. For $1\le n\le100$, add each next reciprocal square in reduced rational arithmetic and test that both numerator and denominator are integer squares. The only successes are $H(1)=1$ and $H(3)=49/36$. The [exact verifier](verify.py) performs all these checks.

The 2014 source discussion includes Will Jagy’s computations of numerator valuations and Greg Hurst’s verification of the first 100,000 indices. The short-interval argument above uses a quadratic nonresidue after clearing the denominators at a single prime and gives the all-index conclusion. [Original question and computations](https://math.stackexchange.com/q/997604) · [Registered statement](https://github.com/lefttosolve2/open-math-agents/pull/35008)
