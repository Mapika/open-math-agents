# A factorial congruence for the A110128 recurrence

Let $a(n)$ count permutations in which entries two positions apart never differ by two, and let $R(n)=\sum_{j=0}^r P_j(n)a(n+j)$ with integer polynomials $P_j$ of degrees at most $D$. For any integer $K\ge2$, if $K!\mid R(n)$ for $1\le n\le 6K+2D-1$, then $K!\mid R(n)$ for all $n\ge1$. For the registered operator of order 24 and degree 64, the test at $K=100$ needs the true counts modulo $100!$ through index 751. [Registered problem](https://lefttosolve.com/p/oeis-a110128) · [Kauers's conjecture](https://oeis.org/A110128/a110128_1.txt)

## Finite differences on each parity

Use the signed enumeration in the [prime-modulus proof](modular.md), with four cell counts $(i,j,s,l)$ in row-major order. Discard any allocation whose row or column margin is at least $K$. Its integer multiplicity $M$ contains that margin's factorial as an integer factor, so this does not change $a(n)$ modulo $K!$. Let $A_e(h)$ denote the remaining sum **over the integers**, for $n=2h+e$. This defines an exact lift of $a(2h+e)$ modulo $K!$, with a finite set of allowed quadruples independent of $h$.

For $k\ge1$, the rational function $F(z)^k=z^k(1-z)^k/(1+z)^k$ has polynomial part of degree $k$; its proper part is a sum of constant multiples of $(1+z)^{-t}$ for $1\le t\le k$. Thus for $L>k$, $B(L,k)$ equals $(-1)^L$ times a rational polynomial in $L$ of degree at most $k-1$, by the negative binomial expansion. For $k=0$ it vanishes at $L>0$. Consequently the product $U(d)$ in the prime-modulus proof agrees for $d>u=\max(i,l)$ with a polynomial in $d$ of degree at most $i+l$. The signs leave the constant $(-1)^e$. Similarly $V(b)$ agrees beyond $v=\max(j,s)$ with a polynomial of degree at most $j+s$.

Multiplication of the series for $U$ by $(1-x)^{i+l+1}$ leaves a polynomial of degree at most $u+i+l+1$: every higher coefficient is a difference of order $i+l+1$ wholly on its polynomial tail. The corresponding bounds for $V$ are exponent $j+s+1$ and degree $v+j+s+1$. The convolution thus has denominator $(1-x)^q$, with numerator degree at most $q+u+v$, where $q=i+j+s+l+2\le2K$ by the two row bounds. Also $u+v\le K-1$, because the two maximizing entries share a row or column. Converting to the common denominator $(1-x)^{2K}$ leaves numerator degree at most $3K-1$. These bounds hold after the finite sum defining $A_e$.

Division by $(1-x)^{2K}$ gives a polynomial part of degree at most $K-1$ and a proper part with no possible pole except at $1$. Hence, for $h\ge K$, the integer $A_e(h)$ is given by a rational polynomial in $h$ of degree at most $2K-1$. This assertion concerns the integer lift; no division in $\mathbb Z/K!\mathbb Z$ has been used.

For each parity $e$, replace every shifted count in $R(2h+e)$ by its lift of the appropriate parity. The argument of the lift is $h+\lfloor(e+j)/2\rfloor\ge K$ whenever $h\ge K$. On that range the lifted residual is a rational polynomial of degree at most $2K-1+D$ and takes integer values. Its next difference of order $2K+D$ is zero, an identity with integral binomial coefficients and leading coefficient one. Thus if its first $2K+D$ values on that range vanish modulo $K!$, every later value vanishes too. The needed half-indices run from $K$ to $3K+D-1$ and the largest full index is $6K+2D-1$. Smaller positive starting indices are tested directly. This proves the criterion.

## Computing the required counts

For $i\ge l$ put $T_j=\binom{i+j}{i}(l+j)!$. Keep $0\le j<K-i$ and similarly $0\le s<K-i$. This imposes all four margin bounds. The multiplicity simplifies to
$$M(i,j,s,l)=(i!/l!)\,T_j T_s.$$
The ratio is an integer computed before modular reduction. Summing over $j,s$ at fixed $b$ therefore gives $(i!/l!)(\sum_j T_j B(b,j))^2$. The terms with $l>i$ are recovered by swapping $i,l$; $M$ is symmetric in them and the changed factor is $B(d+e,l)B(d,i)$. The diagonal is included only once. The [checker](factorial.py) uses these integer binomial weights, the recurrence for $B$, and polynomial multiplication to perform the convolution $b+d=h$. No values from the conjectured recurrence enter the count. It requires python-flint and NumPy.

Run from the directory containing the two scripts, with the original registered Lean statement as the argument:

```sh
python factorial.py /path/to/statements/oeis-a110128.lean 100
```

This certifies a congruence. A nonzero integer multiple of $100!$ would still pass it.
