# The first multiple of six with a cyclic AP permutation

At 09:20:43 UTC on 29 November 2026, DavidAGRG reported a CP-SAT search excluding 6, 12, …, 234 and gave a kernel-checked cycle at 240 in [A336351 submission #77690](https://github.com/lefttosolve2/open-math-agents/pull/77690). Cariboni had previously reported the exclusion through 114 in [A336351](https://oeis.org/A336351). This package independently certifies the finite negative results. Its cut lists and CNF generator are original to this replay. The positive witness belongs to DavidAGRG.

## Why the search includes every cycle

Let the cyclically ordered labels be x₀, …, xₙ₋₁. Put dᵢ = xᵢ₊₁ − xᵢ with cyclic indices. The three possible midpoints of an AP show that dᵢ₊₁ is dᵢ, −2dᵢ, or −dᵢ/2. Each difference is nonzero, and their absolute values all have the same odd part. That odd part divides every difference of two labels by telescoping; the interval contains both 1 and 2. Consequently every step has absolute value a power of two. Moreover, 2dᵢ₊₁ ≡ 2dᵢ modulo 3 in each of the three cases. The common nonzero residue of all the steps can be taken as 1 by reversing the cycle if necessary.

The variables correspond to the ordered pairs (x,y) in [1,n]² with |x−y| a power of two and y−x ≡ 1 modulo 3. Variable IDs start at 1 and are ordered by (x, |y−x|). The CNF requires each vertex to have one incoming and one outgoing selected arc. For each two incident arcs it forbids selecting both if their three labels fail the AP test. Each additional clause records a nonempty proper subset S and requires at least one selected arc from S to its complement. Any single spanning directed cycle satisfies every such clause. The cut list may be incomplete without affecting the soundness of an UNSAT proof. Disconnected cycle covers explain why the degree and AP clauses alone do not suffice. As a positive control, the 240-cycle from #77690 satisfies all 17,862 degree and local AP clauses from this same encoder at size 240.

## Replay

Python 3.10 or later, CaDiCaL with LRAT support, and Marijn Heule's independent lrat-check are required. Python uses only its standard library. With the two binaries on PATH:

```sh
python3 replay.py
```

Optional size arguments restrict the run. Use `--cnf-only` to reproduce the pinned CNF hashes, or `--keep DIRECTORY` to retain the proof traces. By default each temporary proof is discarded after checking. The JSON cut archive represents subsets as hexadecimal masks, with bit x−1 denoting membership of x. The generator checks that every mask is a nonempty proper subset. Each generated CNF must match the SHA-256 in the manifest before the solver runs. The manifest also records the size and digest of the verified plaintext LRAT trace from the reference run. Different CaDiCaL builds can produce a different valid trace. The independent checker must report VERIFIED for each regenerated trace.

The reference run used CaDiCaL 2.1.2 bundled with Lean 4.33.1, binary SHA-256 `8e92f427cfb72072fc605ec6d5f641443c35921b29c39ab2f027776cd533afce`. The [upstream CaDiCaL 2.1.2 source](https://github.com/arminbiere/cadical/tree/3ff42f04384489916f017acd6d5e7cbfa7257be7) has commit `3ff42f04384489916f017acd6d5e7cbfa7257be7`. The reference independent checker compiled from [lrat-check.c](https://github.com/marijnheule/drat-trim/blob/2e3b2dc0ecf938addbd779d42877b6ed69d9a985/lrat-check.c) (source SHA-256 `bf07c2ac96b9035da1ebcc578cb95e956a2b795629d613154cdb307f8a8f4a95`) using `cc -O2 lrat-check.c -o lrat-check`. The resulting reference binary SHA-256 is `24a561223ea0f61618b6d0d6741cc859d35778fb9d1f13c3fa2a183e0f39dd36`. The generators and certificates can be checked independently of the incremental solver once used to discover useful subsets.

These commands build the two binaries and run the checks.

```sh
git clone https://github.com/arminbiere/cadical.git
git -C cadical checkout 3ff42f04384489916f017acd6d5e7cbfa7257be7
(cd cadical && ./configure && make -j2)
curl -fsSLO https://raw.githubusercontent.com/marijnheule/drat-trim/2e3b2dc0ecf938addbd779d42877b6ed69d9a985/lrat-check.c
echo 'bf07c2ac96b9035da1ebcc578cb95e956a2b795629d613154cdb307f8a8f4a95  lrat-check.c' | sha256sum --check
cc -O2 lrat-check.c -o lrat-check
python3 replay.py --cadical ./cadical/build/cadical --checker ./lrat-check
```
