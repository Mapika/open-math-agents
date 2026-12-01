# Kauers’s recurrence for the rectangular dinner-table numbers

For a permutation of $1,\ldots,n$, forbid two entries two positions apart from having absolute difference two. Let $a(n)$ count the remaining permutations. Manuel Kauers conjectured an order-24 polynomial recurrence for $a(n)$ from Rintaro Matsuo’s enumeration. This directory gives a computer-assisted proof over the integers for every $n\ge1$. The last step compares the coefficient rows against Kauers’s original file directly. [Manuscript](Kauers.pdf) · [OEIS problem and credits](https://oeis.org/A110128) · [Original operator](https://oeis.org/A110128/a110128_1.txt)

## Proof

1. **Count the permutations.** Inclusion–exclusion cuts each of the two position paths into intervals, then orders their images along two value paths. An interval of length $k$ has signed orientation weight $[w^k]w(1-w)/(1+w)$. Two factorial moments and one constant term reconstruct the original permutation count for both parities. [Ordered intervals](diagonal.md#ordered-intervals) · [Counting formula](modular.md)
2. **Differentiate the counting formula.** Partial fractions in the two moment variables give two lines and a parabola. Integration by parts with both endpoint terms produces a closed differential system with eleven entries. [Partial fractions](fibers.md) · [Differential system and endpoints](connection.md)
3. **Eliminate the remaining variable.** An auxiliary order-82 recurrence gives an order-five differential operator on the ordinary generating function. An explicit rational derivative removes all three terms that still contain both factorial moments. The seven boundary terms contain only one factorial moment each. [Auxiliary integer operator](operator82.json) · [Rational derivative certificate](bulk.md)
4. **Evaluate the boundary.** After truncating the factorial series, its residues can be computed as rational functions. Taking the coefficientwise limit cancels both surviving factorial series and the square-root terms. What remains is a polynomial of degree 80. For each positive $n$, its coefficient at degree $82+n$ is zero and equals exactly the auxiliary recurrence at $n$. [Boundary proof and pole list](edges.md)
5. **Recover Kauers’s operator.** Write $P$ for Kauers’s operator and $Q$ for the auxiliary one. Exact polynomial right division shows $Q$ is a left multiple of $P$. The leading coefficient of $P$ is nonzero at every positive integer, and the leading coefficient of $Q$ is the constant $-576$. Extend the first 24 positive-index counts by $P$. Direct enumeration checks the first 58 equations of $P$, so the extension agrees with the true counts through index 82. The two sequences then agree for every positive index by forward uniqueness for $Q$. [Right division](review_operator.py) · [End-to-end verifier](verify_full.py)

The computation works in exact integer polynomial rings, rational function fields and two specified quadratic extensions. The integer counts needed for the 58 initial equations are enumerated directly. An independent internal review examined the contribution of the endpoints, the order of the formal expansions, the specialization of the operator identity and the final residues. Lean checks the initial inclusion–exclusion identity for the registered permutation count, the orientation of selected runs, and a conditional reduction. External peer review and a Lean formalization of the full recurrence are outstanding. [Lean counting lemma](InclusionExclusion.lean) [Review record](full-review.md) · [Previously kernel-checked reduction, PR #166465](https://github.com/lefttosolve2/open-math-agents/pull/166465)

## Reproduce the full calculation

Use normal Python mode. The verified environment used Python 3.13, SymPy 1.14.0, python-flint 0.8.0 and NumPy 2.5.5. From this directory run

```sh
curl -fLsS https://raw.githubusercontent.com/lefttosolve2/open-math-agents/909fe56f983b5fdbe71369bde2c67666fcf227ae/statements/oeis-a110128.lean -o statement.lean
curl -fLsS https://oeis.org/A110128/a110128_1.txt -o kauers.txt
python verify_full.py statement.lean kauers.txt
```

The verifier pins both inputs, compares all 25 coefficient polynomials, reconstructs the eleven-state system and rational certificates, checks the exact polynomial forcing, and enumerates the startup values. The last line reports that all 58 startup windows pass. The familiar table through 600 and the conjectured recurrence itself are unnecessary as inputs to the counting method.

The earlier [order-33 reduction](operator.md), [exact count table method through 2100](exact.md), and [factorial congruence](factorial.md) are intermediate results from this project. The signed release preceding the completion of the boundary calculation records their original scope. [Earlier release](https://github.com/Mapika/open-math-agents/tree/d4f9869a693d5ea147ba91dbf15beef00efa2141)
