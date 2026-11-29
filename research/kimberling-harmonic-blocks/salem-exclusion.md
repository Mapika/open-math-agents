# Lean exclusion of the Salem alternative

For each of Kimberling's three sequences, [RegisteredPisot.lean](RegisteredPisot.lean) proves that if the sequence satisfies its registered rational linear recurrence, then the limit $L$ of its consecutive-term ratios is a **Pisot number**. The same theorem encloses $L$ in the certified interval of width $2^{-700}$ for that sequence. It allows arbitrary recurrence order. For A225921 it retains the registration's arbitrary starting index.

A Pisot number is a real algebraic integer greater than one whose other algebraic conjugates all have modulus strictly less than one. In particular, the theorem rules out a Salem growth factor in every degree. The [written disproof](pisot.md) rules out the remaining Pisot case by a finite Schur coefficient search. Formal verification of that last argument is still in progress.

## How the formal proof works

1. The [growth theorem](formal-growth.md) provides a positive bounded-error exponential approximation to the actual sequence. An integer sequence satisfying a rational recurrence on a tail has a monic integral annihilating polynomial. A minimal tail recurrence detects every conjugate of the growth factor, and every other conjugate has modulus at most one.
2. If a conjugate lies on the unit circle, the reciprocal of the growth factor is also a conjugate. Any additional nonzero root strictly inside the disk would have all its conjugates in the closed disk and would contradict the integer norm bound. The minimal tail polynomial has simple roots and constant term $1$ or $-1$. This gives an integer continuation on all of $\mathbb Z$, agreeing with the raw source sequence from a finite cutoff onward. It is a sum of a leading exponential, a reciprocal exponential and finitely many unit-modulus modes.
3. Applying the centered second difference cancels the leading exponential. On the finite torus of unit phases, simultaneous returns along unbounded times propagate the asymptotic interval $[0,1]$ to every integer index of the unit-mode sum with its constant term. The [backward propagation lemma](Backward.lean) then forces the half-integer continuation to match the first three centered endpoints.
4. The [finite obstruction](finite-obstruction.md) excludes such a continuation. In two sequences there is no possible predecessor at index zero. In the third, two forced predecessors lead to an interval containing no half-integer at index $-2$.

This adapts Boyd's backward argument to Kimberling's strict harmonic blocks. [Boyd's paper](https://www.numdam.org/item/AST_1979__61__35_0.pdf) · [Source report](https://github.com/lefttosolve2/open-math-agents/issues/123776).

## Replaying the final theorem

Use the pinned Lean 4.33.1 registration environment and the search path that includes the three original statement modules. Start with the modular files in [formal-growth.md](formal-growth.md) and [finite-obstruction.md](finite-obstruction.md). Build these remaining modules in order.

1. UnitRoots, SimpleRoots, MinimalTail, RootConstraints, NoJordan, Expansion, IntegerCharacteristic, BiExtension, TailForm, SourceExtension.
2. UnitReturns, ModeFilter, FromTail, RegisteredPisot.

Run `lean -o Module.olean Module.lean` and `leanchecker Module` for each. The final theorem is `HarmonicSpectral.three_pisot`. Its only axioms are propositional extensionality, classical choice and quotient soundness.
