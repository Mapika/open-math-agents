# Roundoff enclosure for the normalized forward FFT

The function `transform` in `../gap/fft.cuh` accepts N=2^m, 0≤m≤28.
The input x is binary64 complex, already bit-reversed, and the output has natural
order. Use the complex Euclidean norm |·| and put L=N^(-1)Σ (|Re x|+|Im x|).
Assume |x|≤2^500 and that each supplied table entry differs from its specified
positive-sign unit root by at most 2^-49 in Euclidean norm. Then each output
differs in modulus from the exact negative-sign normalized DFT of x by at most

    2^-43 L + 2^-990.

For different intended input samples with errors ρ_j measured in Euclidean
norm, add N^(-1)Σρ_j. A bound for the real part follows from the complex bound.

## Butterfly and the error constant

In the CUDA 13.0 [binary64 intrinsic specification](https://docs.nvidia.com/cuda/archive/13.0.0/cuda-math-api/cuda_math_api/group__CUDA__MATH__INTRINSIC__DOUBLE.html),
the explicit round-to-nearest multiply/add/subtract instructions in this code
do not contract. Put u=2^-53, t=2^-1074. Each elementary rounded result has
error at most u times the absolute exact result plus t, allowing subnormals.
Halving a binary64 number is exact apart from at most t of absolute error.

To multiply two complex binary64 numbers w and b, four products are rounded
and two component sums are rounded. The two componentwise sums of absolute
unrounded products have Euclidean norm at most √2 |w||b|, by Cauchy–Schwarz
on each row. Thus the product-rounding contribution has norm at most
√2 u |w||b|+2√2 t. Rounding the two component sums adds at most
u times (|w||b| plus this contribution), plus √2 t. The full error is
at most 3u |w||b|+5t. Complex conjugation just changes signs.

For a true unit twiddle ω and stored w with |w−ω|≤16u, we have |w|≤1+16u.
The computed product p differs from conj(ω)b by at most 20u |b|+5t.
The subsequent componentwise sum or difference has rounding error at most
u(|a|+|p|)+√2 t. Halving introduces at most √2 t in norm. Consequently,
either computed butterfly result differs from its *local* exact
(a±conj(ω)b)/2 by at most

    24u (|a|+|b|)/2 + 8t.

All these bounds apply to computed input values, independently of cancellation.

## All stages

Let M be the average of the Euclidean norms at the original leaves of a stage-l
partial transform. Its exact intermediate has norm ≤M. With η=24u, the
error is bounded by

    ((1+η)^l−1) M + 8t Σ_{i=0}^{l−1}(1+η)^i.

Indeed, rounding-free transformation averages the two child errors. The local
bound then adds η times the average of the two computed child norms, plus 8t.
The two disjoint leaf sets have equal size. The induction begins with zero
roundoff at l=0. It also bounds the computed magnitudes by 2^501 and thereby
excludes intermediate overflow, including the unscaled additions.
For m≤28, (1+24u)^m−1≤28·24u/(1−28·24u)<2^-43; the additive term is
at most 8·28t/(1−28·24u)<2^-990. The leaf mean is ≤L.

At stage h=2^l, j ranges from 0 to h−1 and each butterfly uses index
j·2^(27−l) of the root table. These are precisely the powers of the primitive
2h-th root. Each output places half the sum in the low half and half the
difference in the high half. Induction on the even/odd decomposition of the
negative-sign DFT gives the claimed order and normalization. The fused small
stages perform the same disjoint butterflies in shared memory with a block-wide
barrier after each stage. The larger stages are separated by kernel boundaries.

## Producing a table within the budget

For `gap/prepare.py`'s compact table each stored component differs from its
exact trigonometric value by <2^-52; hence each complex factor has error
<√2·2^-52. Split d into high/low fourteen-bit parts. The exact product of
their represented roots is exp(2πid/2^28). The product of the *stored* factors
differs by less than 2δ+δ² with δ=√2·2^-52. A binary64 complex multiply has
the additional bound 3u(1+δ)^2+5t proved above; the total is <2^-49.
A fused multiplication-addition, if used in the table assembly, has at most
one rounded product per output followed by a rounded fused final sum and
satisfies the same bounds. The table bound assumes direct multiplication of
the two specified factors, without chains of running-product recurrences.

The computational benchmark is independent of the bound. Compile and run
`nvcc -arch=sm_103 -std=c++17 -O3 test.cu -o test && ./test 7 28`
on an NVIDIA B300, adjusting device ordinal to suit. The test uses trigonometric
test roots and an independent direct long-double DFT reference. Root
certification in production comes from the Arb factor checks and multiplication
bound above. Classical analyses, including [Brisebarre et al.](https://doi.org/10.1145/3368619),
also bound radix-two FFT roundoff. This argument specializes the propagation
to a per-coefficient absolute enclosure using the input mean.
