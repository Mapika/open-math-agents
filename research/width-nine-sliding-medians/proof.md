# Distinct sliding medians of nine letters

R. H. Hardin counts length-seven words obtained by applying the median to each successive triple of a length-nine word over `0,…,n` whose adjacent letters differ. We establish the degree-seven formula in A229017 and Colin Barker’s 2018 generating function and recurrence. We specialize the rank-word method previously used for eight input letters and give the finite enumeration for nine. [OEIS A229017](https://oeis.org/A229017) · [Width-eight proof](https://github.com/Mapika/open-math-agents/tree/27356ca7e3650b42a8ccf215b55889e0940e3aea/research/distinct-sliding-medians)

Replace the input letters by their ranks among the distinct input letters, beginning at zero. All such rank words are generated exactly once by starting at (0) and appending one letter at a time. An existing rank can be appended if it differs from the preceding letter. To append a new rank v, increase every old rank at least v by one and append v. Deleting the last letter and renumbering the remaining ranks gives the unique predecessor. At length nine this gives 3,816,548 words.

For each rank word, let its seven medians use the distinct ranks r₁ < ⋯ < rₖ among the input ranks 0,…,m−1. Its output pattern is the word obtained by renumbering just these median ranks from zero. Set r₀=−1 and rₖ₊₁=m. The lower bounds on the k+1 gaps between output values are the integers gᵢ=rᵢ₊₁−rᵢ−1, including the two exterior gaps. In fact, a concrete output of this pattern, with alphabet 0,…,n and distinct values b₁ < ⋯ < bₖ, is obtainable from the given input rank word exactly when every gap Gᵢ=bᵢ₊₁−bᵢ−1 satisfies Gᵢ≥gᵢ, using b₀=−1 and bₖ₊₁=n+1. Each input embedding requires that much room. Conversely, assign the used median ranks to their specified values, then embed all other ranks into the free alphabet positions in their respective gaps. The resulting embedding preserves both adjacency inequalities and triple medians.

For a fixed output pattern we need the union of these sets of feasible gap vectors. Discard each lower bound dominated coordinatewise by a smaller lower bound. Maintain the indicator of the remaining union as a sum of indicators of translated nonnegative orthants. Adding an orthant with indicator I to a union with indicator U replaces U with U+I−UI. A product of two orthant indicators has lower bound the coordinatewise maximum. An orthant with lower corner g has generating function x^(k−1+Σgᵢ)/(1−x)^(k+1), since its k+1 excess gaps can be chosen independently and n=k−1+ΣGᵢ.

The standalone certificate implements these steps with integer arithmetic. It finds 1, 86, 806, 2,362, 2,812, 1,360 and 200 output patterns with k from one to seven. On the common denominator (1−x)⁸ the summed numerator is

$$
2x+177x^2+566x^3-405x^4-268x^5+121x^6+8x^7-x^8.
$$

This proves Barker’s generating function. Comparing coefficients beyond degree eight proves his recurrence. If cⱼ is the coefficient of xʲ in the numerator, the sequence value at n≥1 is the degree-at-most-seven polynomial Σⱼ cⱼ binom(n−j+7,7). All upper arguments are nonnegative even when n<j, in which case their binomials vanish. Through n=1,…,8 its values are 2, 193, 2,054, 10,735, 38,768, 111,311, 273,124 and 597,477. Exact substitution at these eight points proves the polynomial identity

$$
1260a(n)=50n^7+1631n^6+7511n^5-5950n^4-3115n^3+4319n^2-3186n+1260 .
$$

At n=0 there is no input satisfying adjacent inequality and the constant term of the series is zero. [Executable certificate](verify.py)
