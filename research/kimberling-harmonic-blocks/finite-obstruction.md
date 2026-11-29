# A three-term test for the backward continuation

For each shift $c=5,6,7$, write $s_i=a(i)+c+1/2$ for the centered endpoints at source indices $i\geq 1$. Let $L$ be the actual consecutive-term ratio limit. For any candidate sequence $t$ on all integer indices, put $D_i(t)=t_{i+2}-2Lt_{i+1}+L^2t_i$.

**Finite obstruction.** No sequence of half-integers on the integers can agree with $s_1,s_2,s_3$ and satisfy
$$
-L\ \leq\ D_i(t)-L D_{i+1}(t)\ \leq\ 1
$$
at every integer $i$. For shift five, the first backward step forces $t_0=5/2$ and the next forces $t_{-1}=3/2$. The interval for $t_{-2}$ contains no half-integer. For shifts six and seven the interval for $t_0$ already contains none.

The test applies when $D_i(t)=r_i+v_i$, where $r_i=Lr_{i+1}$ and $0\leq v_i\leq 1$. Subtracting $LD_{i+1}(t)$ eliminates $r_i$. In the resulting inequality the unknown predecessor has coefficient $L^2>0$. Testing the two neighboring excluded half-integers therefore bounds every admissible predecessor. Each numerical comparison uses a rigorously enclosed $L$ and its first three powers. Only the three positive source terms in the table enter these tests.

| Shift | $a(1),a(2),a(3)$ | First impossible index |
|---|---|---|
| 5 | 1, 13, 48 | $-2$ |
| 6 | 1, 14, 50 | $0$ |
| 7 | 1, 16, 58 | $0$ |

**Bounds on the actual forward sequence.** For all three shifts, $-1/4\leq D_i(s)\leq5/4$ for every $i\geq1$. For each $\varepsilon>0$, eventually $-\varepsilon\leq D_i(s)\leq1+\varepsilon$. Writing $u=a(i)+c$, the proof gives the explicit bounds $-16/u\leq D_i(s)\leq1+41/u$ once $u\geq3$. It derives these from the least-endpoint rule and the integer comparison for centered blocks. The first four positions are checked separately for the uniform interval. The existing [backward propagation lemma](Backward.lean) uses uniform bounds to propagate agreement on a tail back to the first three positions.

This supplement formalizes the finite obstruction and the forward estimates in the written argument. To obtain the complete Salem exclusion in Lean, the conjectured recurrence still has to supply the bilateral half-integer continuation and the required residual bounds.

After the modules in [formal-growth.md](formal-growth.md), compile Backward and Curvature. The three Curve modules establish the bounds on the registered sequences. Compile BackwardTest followed by BackFive, BackSix and BackSeven for the finite obstructions. Each Back module states its result for the original unshifted ratio limit and the first three actual registered values.
