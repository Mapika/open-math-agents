# Width-two order polynomials with one short chain

**Theorem.** Suppose a finite poset P can be partitioned into two chains, one with at most five elements. Its weak order polynomial has nonnegative coefficients in all degrees, with no bound on the length of the other chain. Its order polytope therefore has strictly positive Ehrhart coefficients. Ferroni, Morales and Panova posed the unrestricted width-two conjecture and reported checks when both chain sizes are at most five. [Conjecture 7.1](https://doi.org/10.1112/plms.70204)

The proof reduces the unbounded long-chain lengths to 64 multivariate polynomial identities. The accompanying standard-library Python program constructs and verifies these identities in integer arithmetic. The squares in each identity have nonnegative monomial multipliers. [Exact certificate generator and verifier](width_two_short_chain.py)

## The polynomial to certify

Write a and b for the chain sizes, with a ≥ b. A lone chain has order polynomial $\binom{t+a-1}{a}$, so assume b ≥ 1. Let q=a+b. Mark the incomparable pairs on an a by b board, with each chain in increasing order, and write hₖ for its number of placements with k cells in strictly increasing rows and columns. By the width-two rook correspondence these are the descent numbers of the poset. Extracting the linear term from the order-polynomial formula gives
$$
[t]\Omega_P(t)=\frac1q\sum_{k=0}^b (-1)^k h_k/\binom{q-1}k .
$$
Multiply by the positive falling factorial $(q)_{b+1}$. The resulting expression is
$$
T=\sum_{k=0}^b(-1)^k k!\, h_k\,a^{\overline{b-k}},
$$
where $a^{\overline{j}}=a(a+1)\cdots(a+j-1)$ and the empty product equals one. [Alexandersson and Jal, Theorem 5.4 and Lemma 5.6](https://arxiv.org/abs/2410.00127)

For each short-chain element j, the eligible long-chain positions form an interval $(L_j,R_j]$. Here $L_j$ counts elements strictly below j and $R_j$ counts elements that are not strictly above j. Both sequences of endpoints are weakly increasing. Sort the b opening and b closing events by endpoint, placing openings before closings at a tie and respecting the chain order within either type. The resulting word has at least as many openings as closings in each prefix. Between successive events, the eligible columns form exactly the interval from one past the number of closures to the number of openings. Empty intervals of long-chain positions contribute zero rows and are allowed. Rows with no eligible column can all be pooled in one variable $x_0$ since they never participate in a placement.

Fix an endpoint word. Assign a separate variable $x_g$ to the number of rows at each nonempty active column interval $I_g$, keeping the groups in their original order. Thus $a=\sum_g x_g$, including $x_0$. To compute $k!h_k$, take any weakly increasing list of k nonempty groups and write $m_g$ for its multiplicities. Count the strictly increasing column lists $j_1<\cdots<j_k$ with $j_s\in I_{g_s}$. Multiply this count by
$$
\frac{k!}{\prod_g m_g!}\prod_g (x_g)_{m_g}.
$$
Each placement has exactly one group list and one column list. This gives $T$ as an ordinary integer-coefficient polynomial in the group sizes.

## Exact positivity certificates

The verifier begins with the expanded polynomial $2T$. For any negative monomial with two distinct indices u,v, it tries to remove a positive multiple of
$$
M(x)(x_u-x_v)^2
=M(x)x_u^2-2M(x)x_ux_v+M(x)x_v^2
$$
whose middle monomial is the given one, without overdrawing either outer coefficient. Here M is a monomial with coefficient one. Every successful removal keeps an explicit list of the weight and the indices. Once the residual coefficients are all nonnegative, a separate loop expands the recorded squares and checks coefficient by coefficient that the residual plus the squares equals the original $2T$. A failed search, a negative remainder or an incorrect identity stops the verifier. The algorithm uses exact integers throughout.

| Short chain b | Endpoint words checked | Monomial-weighted squares used |
|---|---:|---:|
| 1 | 1 | 0 |
| 2 | 2 | 0 |
| 3 | 5 | 0 |
| 4 | 14 | 79 |
| 5 | 42 | 677 |

Each identity holds for all nonnegative real group sizes, so it proves the sign for all nonnegative integer row counts at once. This verifies the linear coefficient for the entire class. Every induced subposet is still covered by these two chains or is a chain. The order-ideal convolution of Ferroni, Morales and Panova lifts the linear coefficient result to every coefficient by induction on the number of elements. Specifically, for degree r≥2, $r[t^r]\Omega_P(t)$ is the sum over nonempty proper ideals I of $[t]\Omega_I(t)$ times $[t^{r-1}]\Omega_{P\setminus I}(t)$. Translating by one gives strict Ehrhart positivity from the positive leading coefficient. [Ferroni, Morales and Panova, Theorem 3.4](https://arxiv.org/abs/2503.16403)

## Prior work and scope

Brandon Li and Rayan A. Rahmani disproved the unrestricted width-two conjecture. Their 43-element poset has weak linear coefficient $-2098/3179576907$. Li and Rahmani previously proved nonnegativity when one chain has length at most four. The certificate below reaches length five. [Li and Rahmani, paper and verification code](https://github.com/brandonlign/width-two/tree/d0dce5cb6e2caa4a7475045b9472321db230f641)
