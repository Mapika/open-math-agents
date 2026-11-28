# When four-term progressions have minimum hitting density one third

Let D be a finite set of positive steps containing 1 and 2. A hitting set meets every four-term arithmetic progression in the positive integers whose step belongs to D. Write δ for the least attainable natural density. Then δ ≥ 1/3, with equality exactly when **at least one** of the following holds.

1. No member of D is divisible by 3.
2. Every member of D is congruent to 1, 2, 3, 9, 10 or 11 modulo 12.

In the first case take the multiples of 3. In the second case take the residues 0, 4, 5 and 9 modulo 12. If some allowed step is divisible by 3, every periodic optimizer of density 1/3 is a translate of the second construction. For instance, steps 1, 2, 3 attain 1/3, whereas adding step 4 forces a strictly larger optimum. [Zheng’s original question](https://mathoverflow.net/questions/179372) · [Finite-period minimum and even-length lower bound](progression_hitting_density.md)

## What equality forces

The finite-state minimum gives a periodic optimizer. Choose an even period P, enlarging it by an integer multiple when needed, and read the hits cyclically. Consecutive hits are at distance at most four by the step-one condition. Consecutive hits in each parity class are at distance at most eight by the step-two condition. Both parities occur.

Partition the hits into maximal runs of constant parity. In a run with r hits, let E be the sum of its internal gaps and let b and c be its two boundary gaps. Both boundary gaps are odd, hence at most three. The hits immediately outside the run are consecutive in the opposite parity class, so b+E+c ≤ 8. Counting both as distinct integer lifts makes this true even if their residues coincide. Charge the run E+(b+c)/2. The charges sum to P.

A singleton has charge at most three, with equality precisely when b=c=3. For r ≥ 2 the charge is at most 4+E/2 ≤ 2r+2 ≤ 3r. Equality requires r=2, an internal gap of four, and b+c=4. Thus its two boundary gaps are one and three in some order. Summing proves δ ≥ 1/3. At equality every run attains its individual bound.

A boundary gap of one therefore joins two double runs. Each double run has exactly one such neighbor. Pair them across these gaps. The other groups are singletons, and consecutive groups are separated by a gap of three. If a singleton starts at x, the next group starts at x+3. If a pair starts at x, its hits are x, x+4, x+5, x+9 and the next group starts at x+12. In particular, all group starts have the same residue u modulo 3. With s singletons and t pairs in a period, P=3s+12t. Exactly t hits lie in residue u+1 modulo 3, one from each pair.

Suppose 3 divides some d in D. Sum the step-d hitting requirement over the P/3 possible starting residues congruent to u+1 modulo 3. Each of the four positions in a progression permutes this residue class as the start varies. Counting with multiplicity therefore gives 4t ≥ P/3 = s+4t. This forces s=0. Every group is a pair, and the whole optimizer is a translate of the four residues 0,4,5,9 modulo 12.

## Which steps the two constructions hit

When 3 does not divide d, the multiples of three hit every progression of step d within its first three terms. For the period-12 construction, let R={0,4,5,9}. The number of starting residues modulo 12 whose step-d progression misses R is the size of the complement of the union of R−jd for j=0,1,2,3. Direct reduction modulo 12 gives the following table.

| d mod 12 | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 |
|---|---|---|---|---|---|---|---|---|---|---|---|---|
| Missed starts | 8 | 0 | 0 | 0 | 6 | 3 | 4 | 3 | 6 | 0 | 0 | 0 |

This proves sufficiency and, as soon as D has a multiple of three, necessity. If both conditions fail, periodic attainment excludes an unattained infimum of 1/3. The classification uses the equality cases in the earlier parity bound. The periodicity argument adapts the covering method of Bollobás, Janson and Riordan. [Prior covering theorem](https://arxiv.org/abs/0910.3815)
