# A run proof of Peter Bala’s binomial sum for four-letter words

Let W(n) count words with n copies each of 1, 2, 3, and 4 in which adjacent letters differ by at most one. This is R. H. Hardin’s [OEIS A177316](https://oeis.org/A177316). We give a direct counting proof of the sum proposed by Peter Bala on January 14, 2020. The formula also appears in hypergeometric form in the entry. A [uniform transfer determinant](https://github.com/rbajaj5/a183068-supercongruence/blob/main/related-results/A331562UniformRationalDiagonal.md) for these words is available for any alphabet size.

Fix n ≥ 1. Erase the 1s and 4s, leaving a skeleton with n occurrences each of 2 and 3. A gap between two 2s can receive any number of 1s, and a gap between two 3s can receive any number of 4s. A gap between unlike letters must stay empty. At either end the neighboring skeleton letter determines which erased letter may appear. These rules reconstruct each possible word exactly once, since 1 and 4 cannot be adjacent.

If a skeleton begins with 2 and ends with 3, there are k runs of each symbol for some 1 ≤ k ≤ n. The run lengths can be chosen in binom(n−1,k−1)² ways. Each symbol has n−k internal gaps between adjacent equal copies and one exterior gap. For each erased letter, distributing its n copies among the n−k+1 eligible gaps takes binom(2n−k,n) choices. Put j=n−k and define

$$
u_j=\binom{n-1}{j}\binom{n+j}{j}\quad(0\le j<n),\qquad u_{-1}=u_n=0.
$$

Including the reversed choice of endpoint symbols, the contribution is twice the sum of u_j² over 0 ≤ j < n.

If a skeleton begins and ends with 2, let k be the number of runs of 3, so there are k+1 runs of 2 and 1 ≤ k < n. With j=n−k, the run-length choices are binom(n−1,j−1) for the 2s and binom(n−1,j) for the 3s. There are j+1 gaps for 1s, including both ends, and j gaps for 4s. The two distributions contribute binom(n+j,j) and binom(n+j−1,j−1), respectively. Hence this endpoint choice gives u_j u_{j−1} for each 1 ≤ j < n. Interchanging the two sides gives the same count when both ends are 3.

Combining the two cases gives a sum of squares,

$$
W(n)=2\sum_{j=0}^{n-1}u_j^2+2\sum_{j=1}^{n-1}u_{j-1}u_j
    =\sum_{j=0}^n(u_{j-1}+u_j)^2.
$$

Write z_j=binom(n,j) binom(n+j−1,j). Cancellation of factorials gives u_j/z_j=(n²−j²)/n² and u_{j−1}/z_j=j²/n², including j=0 and j=n with the stated zero conventions. Thus u_{j−1}+u_j=z_j. Substitution proves Bala’s binomial sum for every positive n. At n=0 the unique empty word contributes one, as does the sole term of the registered sum (natural-number subtraction).

The split by endpoints explains the cross term in the square. [Bala’s companion entry](https://oeis.org/A352653) and [Straub’s multivariate Apéry numbers](https://doi.org/10.2140/ant.2014.8.1985) give the context for the connection with Apéry numbers.

## The neighboring Apéry numbers

The same decomposition also proves the other form of Bala’s conjecture. Write
$A_n=\sum_{j=0}^n\binom{n}{j}^2\binom{n+j}{j}^2$ for the Apéry numbers. For n ≥ 1 the jth summands of $A_n$ and $A_{n-1}$ are respectively $((n+j)z_j/n)^2$ and $((n-j)z_j/n)^2$, with the second understood as zero at j=n. After subtracting $3z_j^2$, their sum is

$$
\left(\frac{2j^2}{n^2}-1\right)z_j^2
=(u_{j-1}-u_j)(u_{j-1}+u_j)
=u_{j-1}^2-u_j^2.
$$

The right-hand side telescopes to zero because $u_{-1}=u_n=0$. Thus $3W(n)=A_n+A_{n-1}$ for every n ≥ 1.
