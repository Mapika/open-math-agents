# A sharp largest-denominator bound for prescribed numerators

Let q be a positive integer and W a nonempty finite multiset of positive integer weights. Among all representations

    1/q = w₁/d₁ + ⋯ + wₘ/dₘ

using the weights W exactly once, the largest possible denominator is as follows. Sort the weights decreasingly and interchange the final two if m≥2. Begin at Q=q. For each weight w except the last, replace Q by Q(wQ+1). For the last weight z, return zQ. The result is exact, including when weights repeat. Denominators may repeat.

For each intermediate weight w, assigning denominator wQ+1 leaves reciprocal remainder 1/[Q(wQ+1)]. The closing denominator zQ therefore attains the asserted value. For the upper bound reserve any term z/d in any solution. Put the other fractions y_i=b_i/d_i in decreasing order, and run the same greedy recursion on the b_i in this actual order. Write x_i for the greedy reference fractions and D_i for their denominators.

Every reference prefix has residual 1/[q∏D_i]. Suppose there is a first prefix length k where ∑y_i>∑x_i. For A_j=∑_{i≤j}(x_i−y_i), we have A_j≥0 up to j=k−1 and A_k<0. Summation by parts gives

    ∑_{i≤k}(x_i−y_i)/y_i = A_k/y_k + ∑_{j<k} A_j (1/y_j−1/y_{j+1}) < 0.

The positive ratios x_i/y_i thus have arithmetic mean less than 1, so their product is less than 1. Their numerators agree term by term, giving ∏d_i<∏D_i. The positive actual residual 1/q−∑y_i is an integer multiple of 1/[q∏d_i], even if weights and denominators have common factors. Hence it exceeds the reference residual, contradicting the first failure. The full actual prefix has residual z/d≥1/Q, so d≤zQ. This also handles a single weight with an empty prefix.

It remains to optimize this bound over all orders. For T_a(Q)=Q(aQ+1), placing a≥b earlier among intermediate weights cannot hurt, since T_b(T_a(Q))−T_a(T_b(Q))=ab(a−b)Q⁴. If the largest a is last with at least two intermediate weights remaining, swap a with the first weight b. Let c be the next weight. Then

    b T_c(T_a(Q))−a T_c(T_b(Q))=(a−b)Q[cQ(abQ²−1)−1] ≥ 0.

For a>b this uses ab≥2. If a=b the difference is zero. Intermediate maps preserve a ratio advantage ≥1 since T_w(s)/s is increasing. Thus the swap cannot decrease the final bound. This places a maximum weight first whenever at least three places remain. For the final pair, a T_b(Q)−b T_a(Q)=(a−b)Q≥0 places the larger weight last, proving the theorem.

For all weights equal to 1 this recovers the classical Sylvester extremum for a unit target. Soundararajan's prefix-product argument for the unweighted problem motivated the comparison. Hidaka's problem has weights 1 through n and target n. The first public full Lean submission we located for that separate problem is by simondev-yt-bot, at 09:34:46 UTC on 29 November 2026. Our argument for that specific problem was developed independently and its publication came later. Their formalization also proves a general first-overshoot product inequality. The order optimization here handles arbitrary prescribed positive weights. The change of variables W ↦ qW reduces a unit target 1/q to target 1 with scaled weights. [Soundararajan](https://arxiv.org/abs/math/0502247) · [Hidaka](https://oeis.org/A398550) · [earlier formal submission](https://github.com/lefttosolve2/open-math-agents/pull/78421).


## Pairwise distinct denominators

The same maximum can be attained with pairwise distinct denominators, except when q=1 and the two weights are both 1, in which case there is no such representation. Successive intermediate denominators increase strictly. If D=wQ+1 is the last intermediate denominator, the closing one is zQD. Equality is possible only when z=Q=1, so the initial q was 1, there was exactly one intermediate step, and optimal ordering of the final pair gives w≤z=1. In this case the equation 1/d+1/e=1 implies (d−1)(e−1)=1 and thus d=e=2. A single weight always gives a single valid denominator.
