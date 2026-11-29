# The mean summand count for the combined Fibonacci and Lucas basis

Let U(N) be the total greedy summand count for integers 0 through N−1 using all positive Fibonacci and Lucas numbers. Let Z(N) be the analogous Zeckendorf total. Writing φ=(1+√5)/2, we obtain
\[
 U(N)=\tfrac15 N\log_\varphi N+O(N),\qquad
 \lim_{N\to\infty}\frac{Z(N)}{U(N)}=\frac{5-\sqrt5}{2}=1.381966\ldots .
\]
Replacing N by N+1 gives Kimberling’s inclusive sum. Deep Bhattacharjee and Ushashi Bhattacharya previously proved this exact limit in October 2026. The argument below gives an independent derivation of their result. [Bhattacharjee and Bhattacharya, *The Number of Terms in Greedy Fibonacci–Lucas Representations*](https://hexagonmath.org/2610.00478v1). This value lies strictly between 1.2 and 1.4. [Kimberling, §6](https://cs.uwaterloo.ca/journals/JIS/VOL23/Kimberling/kimber12.pdf) · [A214981](https://oeis.org/A214981).

Write F₀=0, F₁=1, L₀=2, L₁=1. For k≥6 there is exactly one basis number strictly between Fₖ₋₁ and Fₖ, namely Lₖ₋₂. Indeed Lₖ₋₂=Fₖ₋₁+Fₖ₋₃ and Fₖ−Lₖ₋₂=Fₖ₋₄. These identities and monotonicity of the two sequences give the asserted interleaving (the previous Lucas number is at most Fₖ₋₁ and the next is greater than Fₖ). Thus the ordered interval [0,Fₖ) splits into three blocks of lengths Fₖ₋₁, Fₖ₋₃ and Fₖ₋₄. The first block uses its original representations; in the other two the greedy rule takes the corresponding left endpoint once and then uses the ordinary combined-basis greedy representation of the remainder. Consequently, with Sₖ=U(Fₖ),
\[
 S_k=S_{k-1}+S_{k-3}+S_{k-4}+F_{k-2}.
\]

The function kFₖ/5 is an exact particular solution. Indeed Fₖ=Fₖ₋₁+Fₖ₋₃+Fₖ₋₄ and
\[
 F_{k-1}+3F_{k-3}+4F_{k-4}=5F_{k-2}.
\]
Both follow directly from the Fibonacci recurrence. The errors Sₖ−kFₖ/5 obey the homogeneous recurrence with positive coefficients; bounding the finitely many initial absolute errors by C Fₖ and inducting proves Sₖ=kFₖ/5+O(Fₖ).

Here is the passage to arbitrary cutoffs. Choose k with Fₖ₋₁ ≤ N < Fₖ. Repeatedly partition the one incomplete block of the prefix [0,N) using the same three children. Retain each complete child and continue inside the incomplete child, if present. Stop when its index is below six, keeping the bounded residual block. At depth d there are at most two newly retained full children. Each is a translate of [0,Fᵣ) with k−4d ≤ r ≤ k−d, and its greedy representations have a fixed prefix of at most d summands. Its total differs from kFᵣ/5 by O((d+1)Fᵣ), uniformly. Since Fᵣ≪Fₖ φ⁻ᵈ, summing the errors over all depths gives O(Fₖ). The final bounded residual contains O(1) integers whose representations have O(k) summands, so it also contributes O(Fₖ) error. These blocks have total size N. It follows that U(N)=kN/5+O(Fₖ). Since Fₖ≤2N and k=logφ N+O(1), this is the claimed uniform asymptotic.

For ordinary Zeckendorf summands Ballot’s theorem gives Z(N)∼((5−√5)/10)N logφ N, with the convention F₂=1, F₃=2. Dividing by the combined-basis estimate gives the stated ratio. Pihko's earlier mean-value results concern the Fibonacci and Lucas bases individually. [Ballot, *On Zeckendorf and Base b Digit Sums*](https://www.fq.math.ca/Papers1/51-4/BallotZeckendorfBase.pdf) · [Pihko, *On Fibonacci and Lucas Representations and a Theorem of Lekkerkerker*](https://www.fq.math.ca/Scanned/26-3/pihko.pdf).
