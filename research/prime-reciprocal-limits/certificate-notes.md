# Certifying the 600 prime coefficients and locating the two roots in Lean

The four endpoint sign checks in the [paper](reciprocal.md) use the first 600 terms of each prime progression. The Lean files establish that all 1,200 terms are the registered primes in their correct positions, and that each degree-599 polynomial has the indicated sign with a strict margin of one trillionth. The last primes used are 9,643 in the first progression and 9,629 in the second.

The proof checks all possible divisors from 2 through 100 for integers below 10,000. A composite number has a prime factor at most its square root. A separate enumeration lemma identifies the filtered list with the exact zero-indexed `Nat.nth` in the two registrations. The endpoint computation uses integer Horner evaluation with a positive denominator. All four checks run in Lean's kernel.

For either progression let $q_n$ denote its zero-indexed prime. The modules also prove that the analytic factorization in the first formal subproblem of [#119082](https://github.com/lefttosolve2/open-math-agents/pull/119082) and [#119091](https://github.com/lefttosolve2/open-math-agents/pull/119091) follows from the single bound
$$q_n\le 10^{10}(n+1)^2\qquad(n\ge600).$$
They bound the tail uniformly at the chosen radius, transfer the four strict signs to the infinite real series, locate a zero by the intermediate value theorem, and prove absolute summability of the quotient after dividing out its linear factor. The arithmetic-progression estimate enters as a hypothesis in these two final Lean declarations. The paper derives it from the published unconditional theorem of Bennett, Martin, O'Bryant and Rechnitzer. The separate norm estimate for the polynomial multiplier in the second formal subproblem is verified by the rational Python certificate.

[Download the Lean source bundle](prime-factors.tar.xz). It includes the two official problem statements, both submitted reductions, their mathematical dependencies, and a verification script. With the pinned Lean 4.33.1 and Mathlib checkout at revision `0df444a360eaa60ab8c11dca51a86af692955474`, extract the archive and run the following from the built Mathlib checkout.

```sh
lake env python3 /path/to/prime-factors/verify.py
```

The verifier builds the sources in a fresh temporary directory, checks the declarations at their registered types and replays the three final modules in the kernel. The included statements have the upstream placeholders. Neither transfer theorem depends on them.
