# Permutations of a five-column strip with restricted displacement

R. H. Hardin's [OEIS A264337](https://oeis.org/A264337) counts permutations of the cells in an (n+1)-by-5 grid. A cell may stay fixed, move one column left or right in its own row, or move by one of the displacements (1,2) and (−1,−2). Write a(n) for this count. We prove Hardin's empirical recurrence and the generating function and closed form proposed by Colin Barker.

**Boundary data.** Number the columns 0 through 4. At the cut immediately below a row, record two subsets E,D of {0,1,2}. An i in E records that upper cell i maps to lower cell i+2. A j in D records that lower cell j+2 maps to upper cell j. Any permutation maps as many cells across a cut in either direction: both numbers equal the size of the upper rectangle minus the number of its domain cells that map within it. In this grid only adjacent rows communicate. Thus |E|=|D|, giving 20 possible states. The exterior states are both (∅,∅).

**Row transition.** Let (e,d) be the incoming state and (E,D) the outgoing state. In this row the sources d+2 and E have already been assigned, while the targets e+2 and D have already been used. If either pair of sets overlaps, set the transfer entry M[(e,d),(E,D)] to zero. Otherwise set it to the number of bijections from the remaining sources to the remaining targets having displacement at most one in absolute value. This is the permanent of a submatrix of the five-by-five matrix with ones at |i−j|≤1. Conversely, any chain of states with empty ends, together with one such bijection in each row, determines exactly one valid permutation: the states prescribe the cross-row assignments, and the row bijections use the remaining sources and targets exactly once. Hence the number for h rows, h≥1, is the empty-state entry of v_h=v_0 M^h, where v_0 is the unit vector at the empty state.

Encode a subset by the sum of 2^i over its elements, and sort the 20 states lexicographically by their pair of integer encodings. Computing permanents of order at most five gives

    v₁ = (8,5,3,2,3,3,2,3,2,0,2,2,4,2,2,2,0,2,2,2)
    v₂ = (181,105,76,29,76,76,29,76,29,0,29,29,58,29,29,29,0,29,29,29)
    v₃ = (3567,2075,1492,583,1492,1492,583,1492,583,0,583,583,1166,583,583,583,0,583,583,583).

The attached 23-line independent-runnable Python certificate computes all 400 entries from the definition and checks v₃=19v₂+16v₁ coordinatewise. Multiplication on the right by M propagates this identity to every later row count. In particular a(0)=8, a(1)=181, a(2)=3567, and a(n)=19a(n−1)+16a(n−2) for n≥2.

With the OEIS offset 1 this gives

$$
\sum_{n\ge1}a(n)x^n=\frac{181x+128x^2}{1-19x-16x^2},
$$

since 3567−19·181=128. Set $r_\pm=(19\pm5\sqrt{17})/2$. Both satisfy $r^2=19r+16$. The sequence

$$
b_n=\frac{(-21+4\sqrt{17})r_-^n+(21+4\sqrt{17})r_+^n}{\sqrt{17}}
$$

has $b_0=8$, $b_1=181$ and satisfies the same recurrence. Induction gives $b_n=a(n)$ for all $n\ge0$, proving Barker’s radical expression.
