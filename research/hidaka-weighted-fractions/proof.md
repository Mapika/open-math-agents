# The largest denominator in Hidaka's weighted Egyptian fraction problem

Let the distinct numerators be 1 through n, with n≥4. Among all positive integral denominators for which the fractions sum to n, the largest possible denominator is Hidaka's greedy value. The upper bound holds even when denominators may repeat. In the maximizing construction they are distinct. This proves the conjecture in [A398550](https://oeis.org/A398550), including the predicted value 23461703336496719140483553681190653775644680508729640 at n=8. We use Hidaka's construction and a weighted variant of the product argument in [Soundararajan's proof of the Curtiss bound](https://arxiv.org/abs/math/0502247).

Write T_w(q)=q(wq+1). Starting with (n−1)/1 leaves remainder 1. At remainder 1/q, the fraction w/(wq+1) leaves 1/T_w(q). Use the weights n,n−2,n−3,…,3,1 in that order, then close with 2/(2q). This is the source construction. Successive assigned denominators strictly increase: after an intermediate denominator D=wq+1 the new q is qD≥D, and the next intermediate denominator is greater than q. The closing denominator is also greater than its predecessor.

## A prefix bound for weighted fractions

Fix any fraction of a solution; let L be its numerator and d its denominator. Sort all other fractions by decreasing value, writing them as y_i=b_i/d_i. Compare their partial sums with reference fractions x_1,…,x_{n−1}. The first reference fraction is n−1 with denominator 1. Subsequent reference fractions use the rule w/(wq+1) above, starting at q=1. Write v_i for the reference numerators and D_i for their denominators. Every prefix of length k sums to n−1/Q_k, with Q_k the product of its denominators. Choose the reference numerators as follows.

* If L≠n−1, begin with n−1 and put the remaining numerators other than L in decreasing order after it. For k≥2 the first k numerators are exactly the k largest available.
* If L=n−1, use n−1,n−1,n−3,n−4,…,1. For k≥2 the reference numerator product dominates that of the k largest available, since (n−1)² exceeds n(n−2).

Thus for each k≥2 we have ∏_{i≤k} b_i ≤ ∏_{i≤k} v_i. We claim that for every k the sum of the first k actual fractions is at most the corresponding reference sum. The first actual fraction is at most n−1: numerator n has denominator at least 2 since all the other terms are positive, and every other numerator is ≤n−1.

Suppose k≥2 is the first failure. Put A_j=∑_{i≤j}(x_i−y_i), so A_j≥0 for j<k and A_k<0. Discrete summation by parts gives

    ∑_{i≤k}(x_i−y_i)/y_i
        = A_k/y_k + ∑_{j<k} A_j(1/y_j−1/y_{j+1}) < 0.

Hence the average of the positive ratios x_i/y_i is strictly less than 1. By AM–GM, ∏x_i < ∏y_i. Combining this with the numerator product bound gives ∏d_i < ∏D_i=Q_k, with all products over the first k indices. But n−∑y_i is positive and has denominator dividing ∏d_i. It is at least 1/∏d_i > 1/Q_k. This contradicts failure of the prefix bound. At k=n−1 the remaining fraction L/d is therefore at least 1/Q_{n−1}, giving d≤L Q_{n−1}.

## Where to put the closing weight

For a finite multiset of positive integer weights and an initial integer q≥1, apply T_w for all but the last weight and multiply the resulting q by the last weight. The maximum uses weights in decreasing order up to the final pair, placing the smaller of that pair first.

To prove this, when at least three places remain move a largest weight a to the first place. If it is already a T-weight, use adjacent exchanges:
    
    T_b(T_a(q))−T_a(T_b(q)) = ab(a−b)q⁴ ≥ 0       (a≥b).

If a is last, interchange it with the first weight b. Let c be the first intervening weight. For a>b the identity

    b T_c(T_a(q))−a T_c(T_b(q))
       = (a−b)q [cq(abq²−1)−1] ≥ 0

uses ab≥2 and q,c≥1. Equality of a and b is harmless. The resulting ratio advantage persists through every remaining intermediate T, since T_w(s)/s is increasing in s and T_c(T_a(q))≥T_c(T_b(q)). Thus the interchange does not decrease the final value. Repeat on the remaining places. For the last two, a T_b(q)−b T_a(q)=(a−b)q≥0 gives the stated order.

If L≠n−1, the prefix bound followed by multiplication by L uses precisely the multiset n,n−2,n−3,…,1 after the initial fraction. Optimizing the order gives the claimed greedy upper bound. If L=n−1, the multiset after the initial fraction is n−1,n−1,n−3,…,1. For n≥5, arranging both multisets by the proven rule gives the same tail after the first two T-steps. The actual comparison needed is

    T_{n−2}(n+1) − T_{n−1}(n) = n²−3n−1 > 0,

so monotonicity finishes this case too. At n=4 the two optimized upper bounds are 2 T_1(5)=60 and 3 T_1(4)=60. This proves the bound for every denominator in every solution. The construction attains it.

**Publication history.** The first public full proof we located for this source is [simondev-yt-bot’s Lean submission](https://github.com/lefttosolve2/open-math-agents/pull/78421), timestamped 09:34:46 UTC on 29 November 2026. We learned of it on repeating the search after independent derivation. Its prefix-product comparison is a shared part of both proofs, and its submission predates this manuscript’s publication. Our extension to arbitrary prescribed weights at a unit target is given in the companion manuscript.
