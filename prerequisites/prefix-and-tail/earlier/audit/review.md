# Independent internal review of the 4.8-billion floor window

**Verdict on 30 November 2026: PASS, PARTIAL.** For the integer coefficients of Boyd's conjectured 2016 generating function, the update with input window starting at every integer from 4,800,000,000 through 13,700,000,000 inclusive gives the prescribed floor. The adjoining theorem extends the conclusion to infinity. Identification of the true floor orbit across the intervening gap after the connected prefix remains open. This review covers the written and interval proof. No Lean theorem or external review is claimed.

## Source, indexing and contour deformation

Boyd's annotated introduction defines the nonlinear recurrence by equation (1), and assigns the name T to parameter zero. Equation (2) explicitly puts the rounding error in (−1,0]. A275904 gives the proposed rational generating function, including the final negative monomial of degree 6,852,224. Its OEIS sequence offset indexes the seed family, whereas the orbit starts at coefficient zero. Upper and lower floor inequalities use the same coefficient window. [Boyd's original proposal](https://oeis.org/A275904/internal) · [Boyd's definition and rounding convention](https://www.researchgate.net/publication/262181133_Linear_recurrence_relations_for_some_generalized_Pisot_sequences_-_annotated_with_corrections_and_additions)

Expanding the quotient on the circle of radius .9 gives the centered lower quantity with positive packet signs and index s = n+4+M−k′M. Positivity suffices by adding the square (c[n+1]−q c[n])²/c[n] to the centered quantity to reach c[n+1]²/c[n]−c[n+2]. The previous result supplies positivity of c[n], the upper bound on this error, and the short-denominator gap. Evaluating B at 1/5.15 also places the short positive root below that point, since −zB has constant term 1 and is negative there. The lower contour e^(−1.36) is larger than 1/5.15, and the largest contour e^.000525 is less than 1.000605424862. The absence of further short roots out to that radius therefore allows deformation of each packet. It is the individual packets for which this argument is needed. [R83 packet expansion and bounds](https://github.com/Mapika/open-math-agents/blob/dc99e826fc235eb5f7d6f0f04c9169b9c00992b1/a6/saddle.md)

At the lower and upper endpoints the quotients and remainders of n+4+M by D are respectively (701, 2632848) and (2000, 92228). For k′=k+j, elementary substitution gives s=(k+1)y+(1−j)M. The author's k mesh covers 700 through 2000, and the saddle-order mesh extends to 2002. The included upper endpoint coincides with the earlier theorem's lower endpoint.

## Strongest objection and its disposition

At positive tilt the omitted phase at the negative real axis can be opposite in sign and have nearly a thousandfold larger denominator weight. At the old lower endpoint for k this cancellation can remove almost half of the positive integral. A denominator comparison on the positive half-circle alone is insufficient.

The local argument pays for the entire opposite half-circle by bounding the absolute numerator using |1−r exp(it)| ≤ sqrt((1−r)²+rt²), where the factor 1+z is essential. For u≥0 the upper bound on the height increases with u and k′, since b₋ is decreasing there. Thus the skipped radial/order cells contain no usable saddle. For u<−.025 the whole negative half-circle gains at least r⁻¹−r in the real part above b on the integration arc, since cos t≥0 and the even-frequency deficits are nonnegative. The weaker .99 in the checker is safe. For either sign all other arcs use the correct signed odd deficit, absorbing an adverse value with the exponent-two cosine deficit up through 1.58. The sine cubic gives an imaginary modulus lower bound only when its indicated sign is positive.

I checked cancellation of the linear saddle phase in the positive core, the complex logarithm's degree-12 tail with ratio |w|<.8, the product-rule bound on the normalized numerator and the conjugate-arc normalization. The v-core fits on the positive half-circle. On the original radial grid a separate evaluation gives inf V>1.326 and hence 4/sqrt(700 inf V)<.132. Tail clipping begins at a rigorous lower bound for the true core endpoint, so it only increases the absolute tail subtraction. Geometric ratios for the two exterior strings are |B|exp(−Mu) on the left and exp(Mu)/|B| on the right, with the respective signs of u. The combined 400 bound and the short-term inequality both pass on frozen code.

As a separate sign-sensitive attack, `signed.py` uses 176-bit direct complex logarithms and Cauchy phases on both sides, with ordinary interval bounds on the rest of the full half-circles. At n=4,803,409,902 and packet k′=701 the exponent 6,853,106 is even, giving destructive interference. The height is between 986.329027 and 986.329029. In the proposed normalization the positive half lies within 1.0 ± .00495, the opposite half within −.5 ± .0381, and the total within .5 ± .0431. For the full set of possible tilts the submitted interval inequalities retain their stated .04 lower bound.

## Independent displacement cover and replays

`independent.py` uses a fixed nanoradius table at 160 bits, a distinct (k,y) partition, and lower tangents from the left ends of brackets. For every fixed radius the exponent is bilinear in (k,y), hence bounded below by the least corner value. Minimizing also in radius gives a uniform lower bound from the four corner saddle minima. The four corners likewise suffice for an exterior exponent's upper bound at a fixed contour. All 11,148 boxes passed, including 6,174 with only packet zero certified, 707 with only packet one, and 4,267 with both. Minimum certified edge gap exceeded 34.8333. The smallest certified positive-packet exponent exceeded −2390.681. These comparisons cover the selection changes and both exterior strings.

I ran the two submitted checkers against the hashes below. `cells.py` returned **4,638 accepted radial/order subboxes** from 4,590 base boxes. The shared angular mesh produced by `arcs()` has **12,201 elementary angular intervals**, and the standardized positive core uses 100 more intervals. `edges.py` returned **14,550 displacement boxes**. The previously seen 4,629 count does not describe this frozen run.

| File | SHA-256 |
|---|---|
| earlier.md | `9714da9ab64e4b26adee7e1faf4fa4d0b727e12199b47f474919d01971df3ba3` |
| cells.py | `4ad3a7ee0183976553665e314e567f291d04749df3641f9ad3b4a6b8ab868a3a` |
| edges.py | `41e4798d0e241e18b3c3b91b9b4952f999a9d8234cbd9f3afe3f7fbfb35486eb` |
| flex.py | `2afc9dc3f5885f6351262ac4b3fa95949710bcb2da87ed97fd1254389934aec2` |
| local.py | `27a8c20903d2c4a48fcf317e2f6cb1026050d6b4950acc9993b599baa7603186` |
| independent.py | `d2667c953e4a58edb5651d31ba6b348eb0043b98a1305a4f9a94acd601676ccb` |
| signed.py | `57135d4346a445fd8f78af7cba480357b0e21aa5ed90781d627c50ea0b39e951` |
