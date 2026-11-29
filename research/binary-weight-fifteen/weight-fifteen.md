# Infinitely many odd integers of binary weight fifteen whose squares have weight fifteen

Let \(s(n)\) count the ones in the binary expansion of \(n\). Aloui, Jamet, Kaneko, Kopecki, Popoli and Stoll conjectured that for each \(k\in\{14,15\}\) there are only finitely many odd integers \(n\) with \(s(n)=s(n^2)=k\). Their Section 7 gives the 80-bit weight-fifteen example 605642350760526229274625. Splitting that example after the low 41 bits produces two integers that can be moved arbitrarily far apart. [Conjecture 1 and Section 7](https://arxiv.org/abs/2203.05451) · [Published paper](https://doi.org/10.1016/j.tcs.2022.10.018).

**Theorem.** Set \(A=524289\) and \(B=275414254593\). For every integer \(t\ge59\), the odd integer \(N_t=A+2^tB\) satisfies \(s(N_t)=s(N_t^2)=15\). Hence the weight-fifteen part of Conjecture 1 is false.

**Proof.** The table lists the exponents of two in the binary expansion of each quantity. All exponents are indexed from zero.

| Quantity | Positions of the ones | Count |
|---|---|---:|
| \(A\) | 0, 19 | 2 |
| \(B\) | 0, 10, 19 through 28 inclusive, 38 | 13 |
| \(A^2\) | 0, 20, 38 | 3 |
| \(2AB\) | 1, 11, 31, 49, 58 | 5 |
| \(B^2\) | 0, 11, 38, 39, 40, 68, 76 | 7 |

We have \(A<2^t\), so the two blocks of \(N_t\) contribute \(2+13=15\) ones. For its square, write
\[
 N_t^2=A^2+2^t(2AB)+2^{2t}B^2 .
\]
Since \(A^2<2^t\) and \(2AB<2^t\) for \(t\ge59\), all three blocks occupy disjoint positions. The square has \(3+5+7=15\) ones. The integers \(N_t\) are odd and strictly increase with \(t\), proving infinitude.

The authors’ example equals \(A+2^{41}B\). It supplied the two blocks above. The lower bound 59 makes the separation proof uniform and was chosen for convenience. The weight-fourteen question remains separate. Hare, Laishram and Stoll previously used noninterfering blocks for other weights. [Hare, Laishram and Stoll](https://arxiv.org/abs/1001.4170).

Damien Jamet restated the finiteness conjecture for weights 14 and 15 in Chapter 8 of his 2025 habilitation. The threshold 59 above is sharp for validity at every subsequent integer shift: at 58 the cross term's leading bit and the last block's lowest bit coincide, and the square has weight 14. [Jamet, Chapter 8, Conjecture 3](https://hal.univ-lorraine.fr/tel-04983828v1/file/HDR_DJ.pdf).
