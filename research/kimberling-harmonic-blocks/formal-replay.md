# Lean disproofs of Kimberling’s three harmonic recurrence conjectures

Clark Kimberling asked whether the endpoints of successive harmonic blocks form linearly recurrent sequences. For each of the three shifts 5, 6 and 7, Lean proves that no homogeneous linear recurrence with constant rational coefficients can hold on any infinite tail. The order and the starting index can be chosen arbitrarily.

| Sequence | Shift | Search depth | Live vertices | Closed theorem | Reproducible sources |
| --- | ---: | ---: | ---: | --- | --- |
| A225920 | 5 | 61 | 209,506 | [Lean statement](formal/DisproofFive.lean) | [Archive](formal/kimberling-five.tar.xz) · [Manifest](formal/Five.sha256) |
| A225921 | 6 | 53 | 60,583 | [Lean statement](formal/DisproofSix.lean) | [Archive](formal/kimberling-six.tar.xz) · [Manifest](formal/Six.sha256) |
| A225922 | 7 | 56 | 77,274 | [Lean statement](formal/DisproofSeven.lean) | [Archive](formal/kimberling-seven.tar.xz) · [Manifest](formal/Seven.sha256) |

A recurrence of any order would supply an admissible coefficient path at every depth. The finite calculation proves that none reaches the depth indicated in the table. Independent arithmetic replay matched each visited vertex, including its parent, offset and integer digit. Separate Lean guards test the literal registrations and the conclusion for an arbitrary starting index. The closed theorems use the three standard Lean axioms.

Each archive includes the pinned source statements, all proof modules, their checksums and a rebuild driver. The enclosed README describes how to rebuild and run the named kernels. The [written proof](README.md) explains the analytic reduction and its use of the Dufresnoy–Pisot–Boyd method. The [single-file coefficient criteria](coefficient-criterion.md) give the analytic reduction for each separate registration.

The [combined archive](formal/kimberling-all.tar.xz) provides a single build of all three proofs. Its [joint theorem](formal/KimberlingComplete.lean) quantifies over the three original sequences, and the [source manifest](formal/All.sha256) fixes every build input.
