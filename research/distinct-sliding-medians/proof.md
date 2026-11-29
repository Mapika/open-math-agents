# Counting the distinct sliding-median outputs of eight letters

R. H. Hardin's [OEIS A229016](https://oeis.org/A229016) counts the distinct length-six outputs obtained by taking successive triple medians of a word of length eight over the integers from 0 to n. Consecutive input letters must differ. We prove Hardin's empirical polynomial and the generating function and recurrence conjectured by Colin Barker in 2018.

Replace every input letter by its rank among the distinct letters used, starting at zero. A word of ranks of length m can be generated uniquely from its length-(m−1) prefix after rank normalization. If the final letter repeats an earlier rank, append that rank unless it equals the preceding letter. If the final letter introduces a rank v, increase each old rank at least v by one, then append v. The unique length-one word is (0). These two operations are inverted by deleting the last letter and normalizing. They generate all 296,564 possible input rank words at length eight.

Take the six medians of such a word, and let its distinct median ranks be r₁ < ··· < rₖ. Normalizing those six ranks gives its output pattern π. Suppose the input ranks range from 0 to m−1, and set r₀ = −1 and rₖ₊₁ = m. The vector g defined by gᵢ = rᵢ₊₁ − rᵢ − 1 for 0 ≤ i ≤ k records the numbers of distinct input ranks in the gaps between the selected ranks, including both exterior gaps.

For a prescribed output word with this pattern on the alphabet 0 through n, write its distinct values as b₁ < ··· < bₖ, put b₀ = −1 and bₖ₊₁ = n+1, and form its gap vector G by the same consecutive-difference rule. It arises from our fixed input rank word if and only if Gᵢ ≥ gᵢ for every i. Indeed, any realizing input gives an increasing embedding of its ranks into the alphabet and hence these inequalities. Conversely send rᵢ to bᵢ and place the intervening ranks in order within each gap. This preserves distinct adjacent letters and all comparisons involved in the median. For fixed π the nonnegative vectors G correspond bijectively to the concrete output words over all alphabet sizes, with n = k−1 + ∑Gᵢ.

For each pattern π retain the coordinatewise minimal vectors g among all input rank words yielding π. The set of feasible G is the union of their translated nonnegative orthants. The intersection of two such orthants has lower corner given by the coordinatewise maximum of their corners. To form an indicator of the union, start with zero and, for each corner g, replace the current indicator U by U + I(g) − U·I(g), where I(g) is its orthant indicator. Thus each update uses only exact integer addition and coordinatewise maxima. An individual corner s contributes the ordinary generating function

$$
\frac{x^{k-1+\sum_i s_i}}{(1-x)^{k+1}},
$$

since every one of its k+1 gap increments is an arbitrary nonnegative integer.

The accompanying standalone [certificate](verify.py) implements the two inductive constructions above. It finds respectively 1, 48, 300, 580, 412 and 88 realized output patterns with k equal to 1 through 6. Putting their functions over the common denominator gives

$$
\sum_{n\ge0} a(n)x^n =
\frac{2x+91x^2+137x^3-148x^4-4x^5+9x^6+x^7}{(1-x)^7}.
$$

This is Barker's numerator. Clearing the denominator gives his order-seven recurrence for n > 7. To see Hardin's polynomial, let cⱼ be the coefficient of xʲ in the displayed numerator. For n ≥ 1 the resulting coefficient is the polynomial ∑ⱼ cⱼ binom(n−j+6,6). Each upper argument is nonnegative because j ≤ 7. The binomial is zero when n < j and otherwise gives the usual coefficient from the negative binomial series. This degree-at-most-six polynomial agrees at n = 1 through 7 with

$$
\frac{22n^6+396n^5+835n^4-1290n^3+583n^2-366n+180}{180},
$$

as checked in the certificate. Polynomial interpolation gives the asserted identity at every positive integer n. At n = 0 the generating function has constant term zero, in agreement with the absence of a word having distinct adjacent letters.
