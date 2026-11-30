# Independent internal review of the S(3,8) Pisot exclusion

30 November 2026. **PASS.** The full closed interval between u₆₀₀₁/u₆₀₀₀ and (u₆₀₀₁+1)/u₆₀₀₀ is Pisot-free in every degree. The ratio limit belongs to the interval. Coupled with the companion Salem implication, this establishes the a=3 instance of Boyd's nonrecurrence prediction for homogeneous rational constant-coefficient recurrences of any order and onset. The Pisot exclusion in this report is specific to a=3.

## Strongest objection and disposition

A reciprocal minimal polynomial, or an exact Schur parameter of absolute value one, can lead to a finite terminating Schur expansion even when a procedure exhausts every open branch. Both types of endpoint must be considered. For a Pisot number θ>1, let p=1/θ. Its monic minimal polynomial P has simple nonzero roots. The denominator P*(z) has a single root in the closed disk, namely p. If P(p)=0, then irreducibility forces P and its reverse to be proportional, and every root comes paired with its inverse. Each root inside the disk must equal p, since its inverse must equal θ. A reciprocal Pisot polynomial here must therefore be quadratic with integer trace p+θ. This trace lies strictly between 3 and 4 for the entire input interval. Thus the pole remains after reduction. Multiplying P/P* by the sign of its nonzero constant gives a strictly positive integer initial coefficient. Because P*(0)=1, formal power series division has integer coefficients at every order, independently of the sign choice.

The function g=(p−z)f/(1−pz) is analytic on a neighborhood of the closed disk and has unit modulus on the unit circle. For the special coefficient prefix (1,0), g(0)=p and g'(0)=−(1−p²). The Schwarz lemma applied to (p−g)/(1−pg) gives the identity map, hence f=1, contradicting the noncancelled pole. This discards exactly that prefix. Both computations below provably place every other accepted reflection coefficient strictly inside (−1,1). They enclose both endpoints before integer rounding and abort on an unclassified equality. This resolves the endpoint objection throughout the closed input interval.

The recurrence increases the quotient by a positive amount at most 1/u_(n+1), including divisions with zero remainder. The geometric upper bound on the entire increase following r_n is 3/(5u_n). Hence the reported interval covers the actual limit, with both initial values counted at indices zero and one.

## Submitted computation

I traced the matrix fractional transformation against the written derivation. Its determinant BC−AD changes by z(1−t²), its constant denominator remains p, and after n steps its leading determinant coefficient is p² times the current radius. This proves the center and radius formulas for the next integral coefficient. The ceiling of an outward lower endpoint and floor of an outward upper endpoint enclose all integer possibilities, including equality. A finite polynomial f or a rational inner function with a terminating Schur expansion would still enter the endpoint tests. Strict arithmetic assertions cover every continuing branch.

The frozen certificate ran with assertions enabled in python-flint 0.8.0. Its output agrees byte-for-byte with the submitted log. There were 69,393 prefixes including the empty prefix, a peak of 4,583 at length 18, one at length 67 and none at length 68.

## Independent calculation by positive-real moments

The second certificate in moments.py uses no submitted code or polynomial fractional transformations. It obtains a closed dyadic interval of width 2^−1250 containing the two rational endpoints for p, using Python integer division from the original orbit. It works at 1400-bit precision in python-flint 0.9.0. Its reciprocal lies near 2.7899102430774399162. It reproduces every submitted per-length count.

For justification, take H=(1+g)/(1−g)=c₀+2∑_(j≥1)c_j z^j. Since p f₀<1 and g is Schur, H has positive real part in the open disk. The Toeplitz matrices [c_|i−j|] are positive semidefinite. Indeed, integrate the squared modulus of an arbitrary polynomial against Re H(r exp(it)) on a circle, then let r tend to one. The Fourier coefficients converge to the indicated moments. The possible normalized correlations can be derived directly by projecting the endpoint vectors corresponding to indices 0 and n on the intervening n−1 vectors in a Gram representation of this matrix. If the current predictor weights are w₁,…,w_(n−1), the common residual variance is V>0 and the residual covariance is c_n−∑w_j c_(n−j). Cauchy–Schwarz bounds the latter by ±V. By reversal symmetry and orthogonal projection, adding the first residual to the last predictor with weight t equal to that residual covariance divided by V gives new weights (w_j−t w_(n−j)) followed by t, and new variance V(1−t²). At n=1 the predictor is empty and V=c₀. Every accepted denominator is strictly positive in the run.

For n≥1, c_n is the coefficient of z^n in M=1/(1−g), with M₀=1/(1−g₀). The identity (1−pz)g=(p−z)f gives g_n=p f_n+p g_(n−1)−f_(n−1). Thus c_n is affine in the new integer f_n with slope p M₀²>0. The certificate computes the intercept by multiplying out (1−g)M=1, then solves the two covariance inequalities as closed interval inequalities in f_n. It independently checks both initial integers f₀=1,2. The only analytic discard is the equality prefix proved above. Both ceiling and floor take the conservative ends of the interval enclosures. No precision failures, depth cutoffs or undecided equality cases occurred.

## Scope and prior art

I checked the logical interface of the two arguments. The limiting q is the same positive ratio for the same strict floor-plus-one orbit. An eventual rational homogeneous recurrence is a rational shift annihilator on a sufficiently late tail. Its effective roots are algebraic integers by the finite-rank shift-lattice argument. The bounded remainder about λq^n forces the effective root q to be simple and all other effective roots to be in the closed unit disk, with unit-circle roots simple. Shifting removes zero roots. If q has a conjugate on the unit circle, reciprocity forces q to be Salem and the remaining extra factors are cyclotomic. The companion paper rules out this possibility by extension to earlier integer indices. Therefore its implication and the Pisot exclusion have precisely the hypotheses needed, even for an arbitrarily delayed recurrence. The separate Salem review covers the uniform estimates and backward integer tests. This review concerns written mathematics and executable certificates.

Boyd's 1993 paper explicitly says on page 338 that S(3,8), S(4,15) and subsequent family members appear nonrecurrent. His quartic formula is for the formal parameter and is a distinct statement. The Pisot interval method itself is due to Dufresnoy, Pisot and Boyd. Renewed searches with the seed, decimal ratio, original recurrence terms, equivalent labels, GitHub, arXiv and Zenodo found no prior theorem deciding this seed. This records a search result and does not establish priority exhaustively. [Boyd 1993](https://www.researchgate.net/publication/258834801_Linear_recurrence_relations_for_some_generalized_Pisot_sequences) · [Boyd 1978](https://www.researchgate.net/publication/247185150_Pisot_and_Salem_Numbers_in_Intervals_of_the_Real_Line)

Reviewed SHA-256 values

- pisot.md 9f49b8353750a76ac882934fbdf901ca3344f8e93c554c22cafba7fa146287ab
- certificate.py 69669e964131cbdb21a695d2b47c5ca9c71e91b9a9b6f6f8a756a63f7881097a
- replay.log cf2ce0dbcc09f6fc915b31e1972c05122b0722c0d447b28e4f8d9ebc85179f46
- moments.py ee9bbe95ab3ec997ef228afb92b4a3c51b397f40d5945debc7ea7b3debd365d4
- moments.log 2021ac1410e88f1a115286e1002b98f2fde27b60522b592c3cf6dfa0f6ecb756
- companion salem.md 15f5f08c4cbb9f4ae3ebf1a626a3edf7e0a0f25dce25e0b8e561f5c0a57df39a
