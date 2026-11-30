# Reproducing the proof

The [main theorem](README.md) includes the statement, index conventions and coverage table. The [archived prerequisites](prerequisites/README.md) contain the source manuscripts and certificate programs for the prefix, upper inequality and infinite tail. Their signed commit IDs identify the original versions.

## New interval

1. From the `gap` directory, run `sha256sum -c SHA256SUMS`. Follow the [positive-coefficient reproduction commands](gap/positive.md) there to generate the dyadic root inputs, validate the alias bounds, run both GPU sweeps and discharge every rerouted tile with directed complex interval arithmetic. The reference build used python-flint 0.8.0 and CUDA 13.0 with binary64 round-to-nearest. The two device ordinals can each be set to 0 for sequential execution on one GPU with sufficient memory. Every sweep's output must be retained for the final validation.
2. Run `python3 negative.py` from the same directory. It verifies the Taylor coefficients used in the residue argument for every required order. The [negative-offset proof](gap/negative.md) shows why the finite test covers all negative offsets.
3. From the release root run `python3 audit/comparison_check.py` and `python3 audit/residues.py 1536` for the independent aggregate and residue checks.
4. To reproduce the independent offset-grid check on the 20 most delicate tiles, copy `full-review/independent.py` into the prepared `gap` directory. From that directory run `python3 independent.py run-a.log run-b.log`. It reads the newly generated binary inputs, verifies the tiling and evaluates the reroutes with a different contour mesh and inverse Fourier transform.

The [independent integrated audit](full-review/review.md) and [roundoff derivation](full-review/sampler-audit.md) document the strongest numerical objections and how the implementation handles them. The original reviewer checksum list uses paths from the review workspace. The release-wide SHA256SUMS lists the paths in this publication. The computations and adversarial reviews are internal. External peer review and a complete Lean formalization remain outstanding.

## Joining the intervals

The [independent review of the prefix and tail](chain/review.md) checks the source statement, every interval boundary, the strict upper floor inequality and the least-order argument. From the release root run `python3 chain/independent.py` for its separate 32,768-sector upper bound and exact initial-orbit check. The [first two blocks](prerequisites/first-two-blocks/second.md) were also rebuilt from the archived sources, including the first discrepancy of the short candidate. Their replay output is in [chain/first-block-replay](chain/first-block-replay/).
