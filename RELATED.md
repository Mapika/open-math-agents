# Two more recurrence questions

**A uniform cubic for strict downward rounding.** The orbit starting at $a,ab$ stays positive with generating function $(a-x^2)/(1-bx+(b/a)x^3)$ exactly when $a\ge2$ and $a\mid b$. Its least eventual recurrence order is then three. Both the classification and the minimum-order argument have Lean proofs. The previously solved cases of Colin Barker's conjectures are credited in the [proof and formalization](related/strict/README.md).

**The first discrepancy for Boyd's floor family starting at 4.** For $T(4,16k+1)$ the first discrepancy from the specified degree-eight formula occurs at index $24\log(3/2)k+O(1)$. The true term is one larger. Any eventual rational recurrence for this orbit has order at least $(24\log(3/2)-o(1))k$ as $k$ tends to infinity. The proof does not decide the existence of an alternative recurrence for each $k$. [Asymptotic proof](related/four-seed-floor/critical.md) · [Independent check](related/four-seed-floor/critical-review.md)

**The next Shallit seed.** The same approach narrows Boyd’s second case, $S(4,15)$, to a potential recurrence with a Pisot-unit growth rate. [Remaining possibility and degree bound](four/README.md)

A [wider Pisot exclusion interval](wide/wide.md) gives a shorter verification of the $S(3,8)$ growth-rate obstruction.
