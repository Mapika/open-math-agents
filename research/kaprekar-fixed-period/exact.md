# The generating function for decimal Kaprekar cycles of length three

Let $a(n)$ count cycles of exact period three for the decimal Kaprekar transformation, with all three numbers having exactly $n$ digits. Leading zeros are dropped after subtraction. We prove that
$$
\sum_{n\ge1}a(n)x^n=
 \frac{x^8}{(1-x^2)^3}+
 \frac{x^8}{3(1-x^9)}
 \left(\frac{1}{(1-x^2)^5}-
       \frac{1}{(1-x^2)^2(1-x^6)}\right).                          \tag{1}
$$
In particular both Chai Wah Wu’s generating function and his recurrence hold at every stated index. For every $n\ge3$, the coefficient is given by the period-18, degree-five quasipolynomial of Manuel Kauers and Christoph Koutschan (Conjecture 23). Those authors constructed and counted two explicit word families $X$ and $Y$. The step established here is their exhaustion at every width. Joseph Myers published the first 70 counts. The proof below uses exact integer polyhedra to classify the cycles simultaneously over all widths. [OEIS A164735](https://oeis.org/A164735) · [Kauers–Koutschan, §6.8](https://cs.uwaterloo.ca/journals/JIS/VOL26/Koutschan/kout4.pdf) · [Wu’s registered formulas](https://github.com/lefttosolve2/open-math-agents/pull/54523)

## The four sets of histograms

A digit histogram $h=(h_0,\ldots,h_9)$ specifies the complete result of subtracting the ascending arrangement from the descending arrangement. Write
$$
  (A,B,C,D,E)=(h_0,h_1,h_2,h_3,h_4),\qquad Z=h_9-h_0,
  \qquad \delta_i=h_{9-i}-h_i\quad(1\le i\le4).
$$
The histograms on the required three-cycles are precisely the following. Within each row all parameters are integers, and $B,C,E$ *not all equal* means that at least two of these three counts differ.

| $\delta$ | Conditions |
|---|---|
| $(0,0,0,0)$ | $A\ge1$, $Z\ge0$, $B,C,E>Z$, $D\ge Z$, and $B,C,E$ not all equal |
| $(1,-2,1,0)$ | $A=B=Z=0$, $C\ge2$, $D,E\ge1$ |
| $(1,0,1,-1)$ | $A=1$, $C=0$, $Z=-1$, $B\ge0$, $D\ge1$, $E\ge2$ |
| $(2,-1,0,0)$ | $A=1$, $E=0$, $Z=-1$, $B\ge0$, $C\ge2$, $D\ge1$ |

In Kauers and Koutschan’s notation, the first row is precisely the digit histogram of $X_{m,a,b,c,d,e}$: $(A,B,C,D,E,Z)=(e,m+a+1,m+d,m+b,m+c,m)$. Their excluded fixed points $a+1=c=d$ correspond exactly to $B=C=E$. Their $Y_{a,b,c}$ has $(A,B,C,D,E,Z)=(1,a,0,b,c+2,-1)$ and $\delta=(1,0,1,-1)$. Its two cyclic iterates give the other two exceptional rows. Section 6.8, pp. 38–39 of their paper counts both word families and shows that those counts produce their Conjecture 23 for $n\ge3$. Their remaining question was whether other cycles could occur. [Kauers–Koutschan, §6.8](https://cs.uwaterloo.ca/journals/JIS/VOL26/Koutschan/kout4.pdf)

The first row also includes Kay and Downes-Ward’s symmetric and almost-symmetric period-three family in their Example 10. It includes the boundary $D=Z$, allowing $D=0$ when $Z=0$. The other three rows have even width and digit sum $9n/2$. They belong to the balanced-digit-sum class studied by Stan Dolan; he classifies and counts cycles within that class. The exhaustive calculation here covers odd and even widths, balanced and unbalanced digit sums, and the ordinary unpadded transformation. [Kay–Downes-Ward, Theorem 9 and Example 10](https://arxiv.org/html/2408.12257v1) · [Dolan, *K-cycles*](https://doi.org/10.1080/00255572.2026.2680420)

### Digit subtraction

Sort the digits and pair smallest with largest, then the next smallest with the next largest, until both pointers reach the same digit value. For $e>0$ let $u_e$ count pairs with high digit minus low digit equal to $e$, and let $z=n-2\sum_e u_e$. If there are no such pairs the number is a repdigit and cannot be on a period-three orbit. Otherwise write $H=\max\{e:u_e>0\}$, $L=\min\{e:u_e>0\}$, and let $v_i$ be the digit-$i$ unit vector. The padded output is given by the histogram
$$
 h'=\sum_{e=1}^9 u_e(v_e+v_{9-e})+zv_9+
       v_{10-H}-v_{9-H}+v_{L-1}-v_L .                              \tag{2}
$$
The rightmost negative column yields $10-H$ and starts a borrow. All later negative columns yield $9-e$. Each central equal-digit column yields 9. The first positive column yields $L-1$ and clears the borrow; any remaining positive columns yield $e$. The top digit therefore vanishes exactly when $H=1$ and $\sum_eu_e=1$. Such an edge is discarded because its output loses width. All other edges in (2) are full-width.

For any periodic histogram there is exactly one periodic number above it, namely the output number determined by the preceding histogram in its own cycle. A repeat of histograms forces a repeat of the next entire integer; a repeat of integers forces a repeat of histograms. This gives a bijection of full-width cycles preserving exact period. Thus three histograms count once toward $a(n)$.

### Exhaustion over the integers

The paired terms in (2) contribute equally to $h'_i$ and $h'_{9-i}$. The four interior differences of every output are therefore determined solely by the correction $q=v_{10-H}-v_{9-H}+v_{L-1}-v_L$. The 45 possibilities $1\le L\le H\le9$ yield 21 distinct vectors $(q_{9-i}-q_i)_{i=1}^4$. Moreover $Z'=z+q_9-q_0\ge-2$. Consequently every histogram on any nonconstant cycle lies in one of the 21 disjoint sets given by its fixed vector $\delta$, nonnegative digit counts, and $Z\ge-2$. These initial sets may include impossible images; the return test removes them.

The [integer-polyhedron verifier](verify.py) exhausts each set as follows. Its six variables $(A,B,C,D,E,Z)$ range over all integers satisfying these linear conditions. Within each branch, the ten current digit counts are integer-affine functions of the six initial variables.

1. Let $i<j$ be the current low and high digit and $r,s$ their remaining counts. If $r=0$, advance $i$ and load $h_{i+1}$; otherwise test $s=0$ and handle it in the opposite direction. When both counts are positive, pair $t=\min(r,s)$ copies. On $r\le s$, advance $i$ and subtract $t$ from $s$. On $r>s$, advance $j$ downwards and subtract $t$ from $r$. Add $t$ to each of digit coordinates $j-i$ and $9-j+i$ in the provisional output. Record the first and most recent positive gaps, which are $H$ and $L$ by monotonicity.
2. When the pointers meet at a digit $i=j$, its untouched central count is $r+s-h_i$. Each pointer's remaining count already subtracts what its own side has used from the original stock. If the pointers cross the central count is zero. Apply the two corrections in (2) and the full-width test. Each accepted branch now gives an affine output histogram over an explicitly described integer polyhedron.
3. Iterate step 2’s piecewise map three times, retaining the domain throughout. For each resulting branch impose the ten linear equalities $h^{(3)}=h^{(0)}$. Take the union of the resulting integer sets and subtract the one-step return set, computed in the same manner. Divisors of 3 are 1 and 3, so the difference selects precisely the desired period.
4. Compare the difference to the corresponding row of the table, or the empty set if $\delta$ is absent. For each of the 21 vectors the verifier checks equality in both directions using isl’s exact integer-set operations. The strict comparisons are implemented as inequalities with unit slack. There is no bound on width or on any digit count.

Every branch in step 1 is a disjoint and exhaustive split of its incoming region. At every recursive call at least one pointer advances; hence this procedure terminates in finitely many operations independent of width. It uses no guessed interpolation values. Run with Python 3 and islpy 2026.2.2, for example `python verify.py --jobs 4`. A sample of the resulting diagnostics is provided in [verification.log](verification.log). The membership tests and generating-function arithmetic are separate: the verifier proves just the four displayed sets, whose counts are evaluated next.

## Summing the four sets

The width is $2(A+B+C+D+E)+Z+\sum_{i=1}^4\delta_i$. Each of the last three rows therefore contributes the histogram generating function $x^8/(1-x^2)^3$; put each of its three free variables equal to its minimum plus a nonnegative integer. The union contributes three copies. In the first row use
$$
 A=1+a,\quad B=Z+1+b,\quad C=Z+1+c,\quad D=Z+d,
 \quad E=Z+1+e .
$$
Its width is $8+9Z+2(a+b+c+d+e)$. Removing $b=c=e$ and dividing the four-row sum by three gives (1).

For explicit comparison set
$$
 Q=(x-1)^6(x+1)^5(x^2-x+1)(x^2+x+1)^2(x^6+x^3+1).
$$
Multiplying (1) by $Q$ gives
$$
 x(-x^{24}+x^{22}+x^{18}-x^{16}+x^{15}-x^{13}+x^7).
$$
The numerator has degree 25. Extracting coefficients at $n>25$ gives exactly Wu’s recurrence, since the coefficients of $Q$ in increasing degree are
$$
(1,0,-4,0,6,0,-5,0,5,-1,-6,4,4,-6,-1,5,0,-5,0,6,0,-4,0,1).
$$
The denominator is a product of cyclotomic polynomials. Its pole at $1$ has order 6, its other poles have lower order, and the reduced factors include $x+1$ and the ninth cyclotomic polynomial $x^6+x^3+1$. Thus the eventual quasipolynomial has exact degree 5 and least period $\mathrm{lcm}(2,9)=18$. Its leading coefficient is $1/(864\cdot5!)=1/103680$ on every residue.
