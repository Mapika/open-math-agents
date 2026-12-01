# A finite test for the A110128 recurrence modulo a prime

Let $a(n)$ count permutations of $1,\ldots,n$ with $|\pi(i+2)-\pi(i)|\ne2$ at every allowable position. For integer polynomials $P_0,\ldots,P_r$ put $R(n)=\sum_{j=0}^rP_j(n)a(n+j)$. For every prime $p$, if $p$ divides $R(n)$ for $1\le n\le6p-1$, then $p$ divides $R(n)$ for **every** $n\ge1$. This applies in particular to the 25 polynomials of Kauers's conjecture. [OEIS A110128](https://oeis.org/A110128) · [Kauers’s operator](https://oeis.org/A110128/a110128_1.txt) · [Registered statement](https://github.com/lefttosolve2/open-math-agents/pull/117346)

## Counting by intervals

Both the positions and the values form two ordered paths, one per parity. In inclusion–exclusion select the position edges on which the images must be neighbors on a value path. Each component of selected edges (including singletons) is an interval. An interval of size $s$ maps to an interval on one value path. For $s=1$ the inclusion–exclusion weight including orientations is one. For $s>1$ it is $2(-1)^{s-1}$, since either direction is possible and $s-1$ edges are selected. Thus the series for a single interval is
$$
F(z)=z-2z^2+2z^3-\cdots=z(1-z)/(1+z).
$$
Write $B(L,k)=[z^L]F(z)^k$, including $F^0=1$.

Record the number $k_{ij}$ of intervals and total length $L_{ij}$ for each pair of position and value paths. Label the intervals within each cell. Order the labels on the two position paths and independently on the two value paths. Then assign lengths to the labeled intervals with the prescribed cell totals. Forgetting the labels divides by $\prod_{ij}k_{ij}!$, since relabeling acts freely on these ordered lists. This reconstructs the permutation together with its selected edges: intervals adjacent on a position path are separated by an unselected edge even if their images happen to be neighbors. The weight at fixed counts and lengths is
$$
M(k)\prod_{ij} B(L_{ij},k_{ij}),\qquad
M(k)=\frac{\prod_i (\sum_jk_{ij})!\prod_j (\sum_i k_{ij})!}{\prod_{ij}k_{ij}!}.
$$
The path lengths are $h+e,h$ for $n=2h+e$, $e\in\{0,1\}$. Therefore the four cell totals in row-major order are $(d+e,b,b,d)$ with $b+d=h$. Sum the displayed weight over all such lengths and all counts. Inclusion–exclusion and path rearrangements in this enumeration go back to Tauraso and Matsuo. Padhi proved general holonomicity; it does not identify this particular operator. [Tauraso](https://arxiv.org/abs/math/0507293) · [Spahn–Zeilberger and Matsuo](https://sites.math.rutgers.edu/~zeilberg/mamarim/mamarimhtml/perms.html) · [Padhi’s paper and software](https://github.com/jaideepsaipadhi/restricted-permutations-holonomicity)

## Why the test terminates

The integer $M(k)$ is the product of the two row factorials and the two column multinomial coefficients. Interchanging rows and columns gives a second integral expression. Thus a row or column total at least $p$ forces $p\mid M(k)$, even when some cell factorial is divisible by $p$. In the surviving terms $0\le k_{ij}<p$.

Over $\mathbb F_p$, $(1+z)^p=1+z^p$. Hence $(1+z^p)F(z)^k=z^k(1-z)^k(1+z)^{p-k}$ has degree at most $p+k$. Comparing coefficients gives $B(L+p,k)=-B(L,k)$ for $L>k$, including in characteristic two. In particular, for fixed surviving $k=(i,j,s,l)$ the products
$$
U(d)=B(d+e,i)B(d,l),\qquad V(b)=B(b,j)B(b,s)
$$
have period $p$ once $d>\max(i,l)$ and $b>\max(j,s)$, respectively. Their ordinary generating series multiplied by $1-x^p$ have numerator degrees bounded by $p+\max(i,l)$ and $p+\max(j,s)$. An entry attaining the first maximum shares a row or column with either entry in the second maximum. That margin is at most $p-1$, so $\max(i,l)+\max(j,s)\le p-1$. Their convolution at index $h$ sums over exactly the required lengths $d+b=h$. Summing the finitely many surviving counts with their factors $M(k)$ yields
$$
(1-x^p)^2\sum_{h\ge0}a(2h+e)x^h\in\mathbb F_p[x],\qquad \deg\le3p-1 .
$$
Consequently $a(n+4p)-2a(n+2p)+a(n)\equiv0\pmod p$ whenever $\lfloor n/2\rfloor\ge p$. Each shifted $a(n+j)$ inherits the same relation at those indices. The integer polynomials $P_j$ have the same residue at $n,n+2p,n+4p$, so $R$ inherits it as well. If the first $6p-1$ positive-index residuals vanish, the next is forced by the relation at $n=2p$. Induction forces every later residual to vanish. This proves the criterion.

The [integer checker](modular.py) builds the interval coefficients by multiplying $(1+z)F^k=(z-z^2)F^{k-1}$. It evaluates the four-cell enumeration modulo each prime and checks every required starting index against the polynomials in the registered Lean file. The signed 64-bit matrix products contract only nonnegative residues: each dot product has at most $p^2$ terms, each at most $(p-1)^2$. The accumulated anti-diagonal traces for each output have at most $p(h+1)$ terms each below $p$. These bounds fit in the integer representation for the primes used here.

To obtain the integer identity by this method, one would need a uniform proof of the finite tests for infinitely many primes. Any fixed finite list proves divisibility by its product.
