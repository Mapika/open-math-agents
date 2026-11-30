# Three diameter circles with five endpoints in a regular odd polygon

Let $n$ be odd. In the arrangement of circles on the chords of a regular $n$-gon as diameters, a point away from the vertices cannot belong to three circles that use exactly five vertices. Thus any counterexample to [Scott R. Shannon’s conjecture](https://oeis.org/A358746) would require six distinct endpoints, by the earlier [exclusion of configurations on at most four vertices](circles.md). The proof below works in characteristic two before returning to the complex circle equation.

### The projection gives an even binary word

Label the three chords $ab,ac,ef$. Rotate all five endpoints so that $bc=1$, using the unique square root of $bc$ in the odd-order group. Write $b=r$, $c=r^{-1}$, and $a=s$. The common nonvertex point of the first two circles is the orthogonal projection of $s$ on the line through $r,r^{-1}$. The [projection equation](circles.md) for membership in the third circle is
$$
UV-(e^{-1}+f^{-1})U-(e+f)V+2(e/f+f/e)=0,
$$
where $U=s+r+r^{-1}-s^{-1}$ and $V=s^{-1}+r+r^{-1}-s$.

For each primitive $n$th root $t$ over $\overline{\mathbb F}_2$, send a chosen complex primitive root to $t$ by the homomorphism of cyclotomic integers. This map exists because the reduction of $\Phi_n$ has all primitive binary $n$th roots as its zeros, by separability of $X^n-1$ for odd $n$. It is injective on the group of $n$th roots. Here $U=V=s+s^{-1}+r+r^{-1}$ is nonzero: otherwise $(s-r)(s-r^{-1})=0$, contradicting distinctness. Cancel $U$ to obtain
$$
s+s^{-1}+r+r^{-1}+e+e^{-1}+f+f^{-1}=0
$$
at every primitive binary root, using the same eight exponents. Keep the exponents of odd multiplicity and call their set $W$. Its cardinality is even and at most eight. Both $r,r^{-1}$ survive: these are distinct endpoints, and none of $s,e,f$ equals either one.

### Short words split into cyclotomic cosets

Call a subset of a cyclic group a *vanishing set* if its binary sum evaluates to zero at every faithful character of the group into $\overline{\mathbb F}_2^\times$. Our set $W$ is a vanishing set. Put $H=\mu_{\gcd(n,105)}$ inside the original cyclic group $\mu_n$.

Each intersection of $W$ with a coset of $H$, translated into $H$, is a vanishing set there. To see this, split off a full prime power $q^h$ of $n$ by the Chinese remainder theorem. Fix a faithful character of the complementary factor and vary the faithful character on the $q^h$ factor. The polynomial of degree below $q^h$ obtained by grouping terms with like $q^h$-coordinate is divisible by $\Phi_{q^h}$ over the binary field containing its coefficients. Indeed it vanishes at all primitive $q^h$-roots. This says exactly that the $q$ evaluated bins for each residue modulo $q^{h-1}$ are equal, since $\Phi_{q^h}=\sum_{j=0}^{q-1}X^{jq^{h-1}}$. The contribution of each such residue group therefore vanishes separately at all faithful characters. For $q>8$ one of the $q$ bins is empty, so each individual bin vanishes separately. For $q\le7$ separate instead the residues modulo $q^{h-1}$, retaining their top digit. Repeat with every prime factor. The resulting intersections are the coset pieces claimed above. Translation into $H$ preserves vanishing because every faithful character of $H$ extends to a faithful character of $\mu_n$ (reduction of units modulo a divisor is surjective).

The same argument for a word of weight at most four separates every prime except three, and retains just the top ternary digit. Hence any nonempty vanishing set of size at most four in odd order is one whole coset of the subgroup of order three. In particular it has size three. This rules out $|W|=2,4$. Since the only possible cancellation among the four reciprocal pairs is either the identity paired with itself or an entire pair cancelling its inverse pair, sizes six and eight have a useful consequence: at size eight every member of every pair survives; at size six precisely one of $s,e,f$ is the identity, and the other three pairs survive. Indeed the five physical endpoints are distinct and the only odd-order root equal to its own inverse is one.

If $W$ meets a nonidentity coset of $H$, it also meets the inverse coset. These two cosets differ since $\mu_n/H$ has odd order, and inversion pairs their sets bijectively. Each has size at most four, so each is a whole coset of the cube roots. No further piece can be nonempty since its size would be at most two. We are left with exactly two cases.

### Two finite checks

If $W\subset H$, all five original normalized endpoints belong to $\mu_{105}$ by the cancellation description. The [exact verifier](five_binary_check.py) tests this single group. Choose a primitive complex 105th root and write exponents in $\mathbb Z/105$. A Galois automorphism puts the exponent of $r$ at a positive proper divisor of 105; $r=1$ would give $b=c$. Run over every $s$ and every unordered pair $e,f$ with the five vertices distinct. Keep a tuple precisely when the reciprocal word vanishes modulo $(2,\Phi_{105})$. This leaves 240 tuples. The original projection polynomial has nonzero remainder modulo $\Phi_{105}$ over the integers in all 240 cases.

Otherwise choose the coset of the cube roots containing $r$ and fix a primitive cube root $\omega$. Because the paired cosets are distinct and $W$ has size six, the three slots $s,e,f$ are, in some order,
$$
 1,\qquad (r\omega)^u,\qquad (r\omega^2)^v,\qquad u,v\in\{1,-1\}.
$$
Indeed the slots other than $r$ must supply the two remaining inverse pairs in these cosets and one identity. Substitute each of the 24 assignments into the original projection polynomial, treating $r$ as an indeterminate. After clearing a power of $r$, take the norm from $\mathbb Q(\omega)$ on the coefficients, and remove powers of $r$. Apart from nonzero rational factors, the resulting polynomials are
$$
\Phi_6^3\Phi_3,\qquad
(X-1)^2\Phi_6^2\Phi_3,\qquad
\Phi_6^2\Phi_3^2 .
$$
For direct verification the program uses $N(A+B\omega)=A^2-AB+B^2$ and checks all assignments. The only odd orders possible for $r$ are one and three, both inside $H$ whenever these cosets are present. This contradicts the choice of a nonidentity coset and completes the proof.

Run the [verifier](five_binary_check.py) with Python 3 and assertions enabled. Its two checks use only integer arithmetic. The five-endpoint result leaves the disjoint three-chord sector of Shannon’s original question open.
