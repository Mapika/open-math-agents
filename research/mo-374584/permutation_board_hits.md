# The largest upper tail for a sparse permutation board

Take a uniformly random permutation of n letters. For a board A with a marked cells in the n by n square, let X count the marked cells visited by the permutation. David Harris asks how large the chance of at least r hits can be when a ≤ n. [Original question, MathOverflow 374584](https://mathoverflow.net/questions/374584)

Write μ = a/n, assume n ≥ 1, and let D be any a marked cells on the main diagonal. For every integer r ≥ 2,
$$
0\le \max_{|A|=a}\Pr(X_A\ge r)-\Pr(X_D\ge r)
\le \frac{2\mu^2e^{2\mu}}{n}.
$$
In particular, if a/n tends to α in [0,1], the limiting maximum is
$$
1-e^{-\alpha}\sum_{j=0}^{r-1}\frac{\alpha^j}{j!}.
$$
This includes the rounding convention a = floor(α n). When α > 0 the additive convergence gives the multiplicative upper estimate requested in the question. When a = 0 the hit count is identically zero.

## A uniform comparison with independent trials

Let R_k count the ways to choose k marked cells in distinct rows and columns, with R_0=1. Let (n)_k be the falling factorial. Each such choice is contained in the random permutation with probability 1/(n)_k. Expanding z^X = (1+(z−1))^X and taking expectations gives the probability generating polynomial
$$
P_A(z)=\sum_{k=0}^{a}\frac{R_k}{(n)_k}(z-1)^k .
$$
This is the classical rook-hit identity. [Mendelsohn (1956), §2](https://doi.org/10.4153/CJM-1956-027-7)

The marked cells are the edges of a bipartite graph on the rows and columns. Its matchings are precisely these choices. By the Heilmann–Lieb theorem its matching generating polynomial factors as
$$
\sum_{k=0}^a R_k t^k=\prod_{i=1}^{d}(1+\lambda_i t),\qquad
\lambda_i>0,\quad\sum_i\lambda_i=R_1=a .
$$
Indeed all roots are real and negative, and the constant coefficient is one. The empty board gives the empty product. Since a ≤ n, each p_i = λ_i/n belongs to [0,1]. Consequently
$$
Q_A(z)=\sum_{k=0}^a\frac{R_k}{n^k}(z-1)^k
      =\prod_i(1+p_i(z-1))
$$
is the generating polynomial of a sum Y_A of independent Bernoulli trials with mean μ. This use of the rook polynomial and the following approximation allow arbitrary concentrations of marked cells in individual rows or columns. [Heilmann and Lieb, *Theory of monomer-dimer systems*](https://doi.org/10.1007/BF01877590)

Use total variation distance, half the sum of the absolute differences of the point probabilities. For k ≤ a,
$$
\frac{R_k}{(n)_k}\le\frac{\binom ak}{(n)_k}\le\frac{\mu^k}{k!},
\qquad
0\le 1-\frac{(n)_k}{n^k}\le\frac{\binom{k}{2}}{n}.
$$
The second inequality is the union bound for a collision among k independent uniform choices from n positions. The sum of the absolute coefficients of (z−1)^k is 2^k. Applying the triangle inequality to the ordinary coefficients of P_A−Q_A now gives
$$
d_{\rm TV}(X_A,Y_A)
\le \frac1{2n}\sum_{k\ge 0}\frac{(2\mu)^k}{k!}\binom{k}{2}
= \frac{\mu^2e^{2\mu}}n .
$$

## The extremal tail

For a ≥ 1, pad the d trials of Y_A with zero-probability trials to get a trials. Hoeffding’s Theorem 4 says that, for independent Bernoulli trials of total mean μ, the upper tail at r is at most that of the binomial law with the same number of trials and the same mean whenever r−1 ≥ μ. Here r ≥ 2 and μ ≤ 1, including the endpoint r−1=μ=1. If r exceeds the number of trials the tails are zero. It follows that
$$
\Pr(Y_A\ge r)\le\Pr(\operatorname{Bin}(a,1/n)\ge r).
$$
On the partial diagonal, every subset is a matching. Thus Q_D(z) = (1+(z−1)/n)^a and Y_D has exactly this binomial law. Apply the total variation bound once to A and once to D. This gives the asserted finite error bound. Finally for a/n tending to α, the binomial law tends to Poisson(α), and the total variation error tends to zero uniformly. [Hoeffding, *On the distribution of the number of successes in independent trials*, Theorem 4](https://repository.lib.ncsu.edu/bitstream/1840.4/2268/1/ISMS_1955_128.pdf)

The partial diagonal can lose at finite n. For n = a = 3 and r = 2, the cells (1,1), (1,2), (2,3) give two hits whenever the permutation sends 2 to 3, with probability 1/3. Only the identity hits at least two cells of the full diagonal, with probability 1/6. The finite error estimate above concerns precisely how much such a board can gain as n grows.


In fact the same obstruction recurs at every odd n ≥ 3. Move the last cell (n,n) of the full diagonal to (n−1,n). Now exactly one pair of marked cells conflicts. This eliminates $\binom{n-2}{k-2}$ choices of k nonattacking cells for k ≥ 2. By the rook-hit identity, the difference of the modified and diagonal generating polynomials is
$$
-\frac{(z-1)^2}{n(n-1)} P_{D_{n-2}}(z),
$$
where $D_m$ denotes the full diagonal of order m. If $q_0,q_1$ are the probabilities of zero and one fixed point in a uniform permutation of n−2 letters, the resulting change in the probability of at least two hits is $(q_1-q_0)/(n(n-1))$. Inclusion–exclusion gives $q_0=\sum_{j=0}^{n-2}(-1)^j/j!$. Choosing the unique fixed point gives $q_1=\sum_{j=0}^{n-3}(-1)^j/j!$. Therefore the modified board wins by exactly $1/n!$ for every odd n ≥ 3.
