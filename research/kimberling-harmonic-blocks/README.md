# No linear recurrence for three of Kimberling’s harmonic block sequences

Clark Kimberling defined a sequence by grouping successive terms of a shifted harmonic series into blocks. Set the first endpoint to 1. Sum the terms from index 2 onward, ending the first block when its sum first exceeds 1. End every subsequent block when its sum first exceeds the preceding block’s sum. He conjectured in May 2013 that the resulting endpoint sequences for the three shifts 5, 6 and 7 were linearly recurrent. Max Alekseyev later reported that no recurrence of order below 50 fit his tests. [Kimberling’s conjectures and Alekseyev’s computations](https://oeis.org/A225918)

**Theorem.** For each of [A225920](https://oeis.org/A225920), [A225921](https://oeis.org/A225921) and [A225922](https://oeis.org/A225922), no homogeneous linear recurrence with constant rational coefficients holds on any infinite tail. Both the order and the proposed starting index can be arbitrary.

For each shift the ratio of consecutive terms tends to a real number $L$ between 2.7 and 3. The harmonic inequalities give arbitrarily narrow, certified intervals for this limit. If a rational recurrence held, $L$ would be an algebraic integer and its conjugates other than itself would lie in the closed unit disk. This leaves two possibilities.

1. A conjugate lies on the unit circle. The recurrence then extends backwards in half-integers after centering the endpoints. A bound on its second differences forces agreement all the way back to the original first term. For shift five there are exactly two admissible predecessors before the extension fails, while for shifts six and seven it fails on the first backward step. [Growth, algebraic alternatives and backward test](harmonic.md) · [Rational interval verifier](salem.py)
2. Every other conjugate lies strictly inside the unit disk. Then $L$ would be a Pisot number. A Dufresnoy–Pisot–Boyd coefficient test lists every possible finite prefix of a power series obtained from its minimal polynomial. The three trees have no admissible prefix left at lengths 61, 53 and 56, respectively. The calculation certifies the inequalities over an interval containing the actual growth constant. [Schur coefficient argument](pisot.md) · [Exhaustive verifier](schur.py) · [Independent integer replay](audit/replay.md)

The [Lean theorem excluding Salem growth](salem-exclusion.md) proves that each registered recurrence conjecture forces the corresponding limit to be a Pisot number in its certified interval of width $2^{-700}$. The remaining Pisot exclusion uses the written argument and both reproducible coefficient computations. An independent finite algebraic-degree test in the first note supplies a further check. These arguments build on Boyd’s methods for Pisot sequences and use the strict endpoint rule defining Kimberling’s sequences.

Run from this directory with Python 3 and python-flint 0.8.0.

```sh
python3 salem.py
python3 schur.py 5 6 7
```

The [single-file Lean coefficient criteria](coefficient-criterion.md) connect each original registration to one closed finite computation.

The [completed modular Lean disproofs and reproducible source archives](formal-replay.md) give the closed kernel results available for this family.
