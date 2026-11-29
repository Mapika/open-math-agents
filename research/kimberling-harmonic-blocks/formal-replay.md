# Kernel-checked disproofs of Kimberling’s harmonic recurrence conjectures

For shifts six and seven, Lean proves that the respective harmonic block sequences satisfy no homogeneous linear recurrence of any finite order with constant rational coefficients, even if the recurrence is required only after an arbitrary starting index. Each disproof combines the analytic argument with a complete finite search checked inside Lean’s kernel.

| Sequence | Shift | Search depth | Live vertices | Source theorem | Reproducible sources |
| --- | ---: | ---: | ---: | --- | --- |
| A225921 | 6 | 53 | 60,583 | [Closed theorem](formal/DisproofSix.lean) | [Archive](formal/kimberling-six.tar.xz) · [Manifest](formal/Six.sha256) |
| A225922 | 7 | 56 | 77,274 | [Closed theorem](formal/DisproofSeven.lean) | [Archive](formal/kimberling-seven.tar.xz) · [Manifest](formal/Seven.sha256) |

A calculation at depth 53 or 56 rules out recurrences of every order because any recurrence would supply an admissible coefficient path at *every* depth. The order of the original recurrence never sets a search cutoff. An independent arithmetic implementation matched each visited vertex, including its parent, offset and integer digit. Independent Lean guards checked the literal conjecture in each registration and the expanded conclusion for an arbitrary starting index. The closed theorems use the three standard Lean axioms.

Each archive contains the original source statements, all proof modules, their checksums and a Python rebuild driver. Unpack it in the pinned Lean and Mathlib environment, then follow the included README to rebuild from source and independently run the named kernels. The [written proof](README.md) explains the two algebraic cases and the Dufresnoy–Pisot–Boyd coefficient method. The [conditional single-file criteria](coefficient-criterion.md) allow the analytic argument to be checked separately.
