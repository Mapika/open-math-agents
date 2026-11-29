# Sublinear excess in the first noninteger of the standard Somos recurrence

Let k≥8, initialize a₀,…,a_{k−1}=1 and thereafter use the usual Somos-k recurrence with unit coefficients. Write N(k) for the first nonintegral index and m=⌊k/2⌋. Hanna conjectures N(k)∈{2k,2k+1}. Hernandez Juan proved existence, the lower bound 2k, and a linear upper bound for the excess. We obtain

    N(k) ≤ 2k + 45⌈√m/3⌉ + 3.

Moreover, for an absolute c>0 the upper natural density of k with N(k)−2k>B is at most exp(−c√B/log B) for all sufficiently large B. In particular 80% of the residue classes of k modulo 10 have N(k)≤2k+16 for all sufficiently large k. Neither estimate proves the two-position conjecture. [Source conjecture](https://oeis.org/A030127) · [Hernandez Juan, §§2.4–2.6](https://hexagonmath.org/pdf/2611.00597v1).

## The cubic supplied by the recurrence

Put A=m−1 and R=⌊(m−1)/4⌋. We use Juan's elimination, equations (2.23)–(2.31). For m≥4096 it gives a cubic P(r) with leading coefficient −889056A and |P(r)|<2^(5m/2) on the integers 0≤r≤R. Whenever the terms a_{2k},…,a_{2k+u} are integers, where 1≤u≤R, P has integer coefficients and (1+A2^r) divides P(r) for every 1≤r≤u. This local use of (2.27) follows directly from (2.23): the denominator-cleared constant uses D₀,D₁, and K_r uses only D_{r−1},D_r. The bound (2.31) is independent of integrality. We use exactly these conclusions of the earlier proof.

## The worst-case bound

Write h=⌈√m/3⌉, d=4h, r₀=25h and u=45h+3. If u≥R, Juan's bound already suffices. Otherwise, suppose all terms from 2k through 2k+u were integral, and set v_r=P(r)/(1+A2^r). For E the unit shift consider the integer operator

    T=∏_{j=1}^h(2^j E−1)^4 = ∑_{j=0}^d t_j E^j.

Its constant coefficient is 1, and ∑|t_j|≤2^(2h²+6h). The first h terms in the geometric expansion of 1/(1+A2^r), multiplied by P(r), are annihilated by T. This follows since the fourth forward difference of each cubic vanishes. The remaining term has magnitude at most 2^(5m/2−(h+1)r). For r≥r₀ with r+d≤u we therefore have

    |Tv_r| ≤ 2^(2h²+6h+5m/2−25h(h+1)) < 1,

because m≤9h². Thus Tv_r is the integer zero. At r=r₀,…,r₀+4(d+1)−1 we have r+d≤u, giving 4(d+1) distinct zeros.

On multiplying Tv_r by ∏_{i=0}^d(1+A2^{r+i}), the resulting function has shape G(r,2^r), where G(r,x)=∑_j t_j P(r+j)∏_{i≠j}(1+A2^i x). It has degree at most d in x and at most 3 in r. It is a nonzero polynomial, as G(r,−1/A)=P(r)∏_{i=1}^d(1−2^i). A nonzero sum of at most d+1 exponentials with distinct real exponents and cubic polynomial coefficients has at most 4(d+1)−1 distinct real zeros: divide by the smallest exponential, differentiate four times to remove its cubic, and induct using Rolle's theorem; differentiation preserves the degree and nonvanishing of the other blocks. This contradicts the zero count. For 8≤k<8192 Juan's finite verification already gives N(k)≤2k+1. The entire change to this part of Juan's argument is choosing the annihilator length as a function of k and tracking the required number of zeros.

## A different obstruction for most orders

Take any prime p>3 with p∤889056 and write t=ord_p(2). Each of the t residue classes A∈−⟨2⟩ modulo p is nonzero, and has a solution 1≤r≤t of A2^r≡−1 modulo p. If the first 4t+1 terms starting at index 2k were integral and 4t≤R, then P would vanish modulo p at r,r+t,r+2t,r+3t. These are four distinct residues since 1≤t≤p−1 and p>3. The cubic has nonzero leading coefficient modulo p, a contradiction. Thus each such class satisfies N(k)−2k≤4t. In particular p=5 gives the asserted bound on all m except m≡1 modulo 5.

For a fixed collection of these primes the Chinese remainder theorem makes the proportion of integers A escaping all obstructions exactly ∏_p(1−ord_p(2)/p). The same proportion holds for k since m=⌊k/2⌋. For a fixed B the condition 4t≤R eventually holds for every p≤B/4.

For sufficiently large X, there are ≫X/log X primes in [X/2,X] by the prime number theorem. For Y=⌊c₀√X⌋ and a sufficiently small absolute constant c₀>0, the product ∏_{j≤Y}(2^j−1) has logarithm at most (log 2)Y(Y+1)/2. The primes in this interval of order at most Y all divide that product; their number is at most its logarithm divided by log(X/2). Consequently ≫X/log X primes in the interval have order >Y. Discard the finitely many primes dividing 889056. With X=B/4, using just these primes, we have ∑ ord_p(2)/p ≫ √X/log X. The product bound and 1−x≤exp(−x) give the claimed upper density. This estimate concerns the limiting upper proportion for each B before B is taken large.
