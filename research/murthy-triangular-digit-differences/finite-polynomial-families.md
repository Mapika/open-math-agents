# Fixed polynomial decimal families in OEIS A087597

Let D(n) be the decimal number obtained by concatenating the absolute differences between successive digits of a nonnegative integer n, read from left to right. A one-digit word gives 0. Write T(r)=r(r+1)/2. The source conjecture of A087597 asserts that infinitely many triangular numbers T(r) have triangular D(T(r)).

**Theorem.** For any nonconstant polynomial f in Z[X] with positive leading coefficient there are only finitely many k≥0 with f(10^k)≥0 for which D(T(f(10^k))) is triangular.

**1. Decimal blocks.** Discard k=0, set K=k−1 and t=10^K. The polynomial P(t)=T(f(10t)) belongs to Z[t]: all nonconstant coefficients of f(10t) are even, and f(0)(f(0)+1) is even. Its degree d=2 deg f is positive and even. Its leading coefficient is H=2a² with a a positive integer, because the leading coefficient of f(10t) is an even integer 2a.

For all large K the ordinary base-t coefficients of P(t), below the highest, are of either fixed nonnegative value h or of the form t−h for fixed h>0. To check this, start with the polynomial coefficients and proceed upward. After subtracting a possible borrow 1 for the preceding position, a nonnegative coefficient stays as is, and a negative one receives t and a borrow of 1 in the next position. All signs and borrows are independent of K once t exceeds all absolute coefficients by 2. The highest block is consequently H or H−1, both positive. The first is followed by a block padded on the left with zeros, the second by a block padded on the left with nines. This follows directly from whether the block immediately below it needed a borrow. All lower blocks have exactly K digits, including leading zeros.

Each of those blocks is a run of zeros or nines followed by a fixed-length word of fixed digits, with the run length K minus the length of that word. (For a negative block use t−h=(t−1)−(h−1).) Thus every nonzero adjacent-digit difference is at a position iK+c from the units digit, with i,c fixed integers independent of K. These positions include differences at boundaries between blocks. Their fixed weighted sum equals a polynomial in t over Q for all large K: the exponent i is nonnegative, because the position stays nonnegative for arbitrarily large K; c<0 only gives a rational constant factor 10^c. We obtain a fixed Q(t) in Q[t] equal to 1+8D(P(t)).

For leading block L=H or H−1, let e=0 or 9, respectively. All differences internal to L contribute t^d D(L), and the difference to the first digit e of the following block contributes t^d |(L mod 10)−e|/10. The next nonzero difference, if any, is at position at most (d−1)K+O(1). The coefficient of t^d in Q(t) is therefore

    C = 8 [ D(L) + |(L mod 10)−e|/10 ].

**2. A nonsquare at the leading end.** Write a=10^h u with 10 not dividing u. Set N=2u², so H=10^(2h)N. If 5 does not divide u, the units digit c of N lies in {2,8}. For h=0, the bracket in C is D(N)+c/10 or D(N−1)+(10−c)/10. In either case v_5(C)=−1. For h>0, L is N followed by 2h zeros, or N−1 followed by 2h nines. The boundary difference in the displayed formula for C then vanishes, and

    C/8 = (10D(N)+c)10^(2h−1), or
    C/8 = (10D(N−1)+(10−c))10^(2h−1),

respectively. Both have 5-adic valuation 2h−1.

If 5 divides u, then u ends in 5, so N ends in 50 and N−1 ends in 49. In either case their final adjacent difference is 5, and D(N), D(N−1) are odd. Appending 2h zeros or 2h nines contributes no boundary difference; neither does the first digit of the following block. Thus C/8 is 10^(2h) times D(N) or D(N−1), and v_2(C)=2h+3. This also covers h=0. In every case C>0 and C is not a square in Q. In particular Q has degree exactly d.

**3. Hyperelliptic finiteness.** The triangular test is equivalent to Q(t) being a square in Z. Factor Q(t)=C G(t)^2 H₀(t) over Q[t] with G monic and H₀ its squarefree monic part. If H₀=1, C nonsquare excludes a nonzero square at every rational t, and the zeros of G are finite. Otherwise deg H₀ is positive and even, because d is even. Remove the finitely many zeros of G. Choose an integer M>0 so h₀(t)=M² C H₀(t) has integral coefficients. If Q(10^K) is a square then h₀(10^K) is a rational square and an integer, hence an integer square. For each of the three residue classes j=K mod 3 put t=b x³ where b=10^j and x=10^((K−j)/3).

If h₀(0)≠0, then h₀(bX³) is squarefree of degree 3 deg h₀≥6. If h₀(0)=0, write h₀(T)=T v(T), with v(0)≠0 and v squarefree. From y²=b x³ v(bx³) we get x|y; hence (y/x)²=b x v(bx³). This last polynomial is squarefree of degree 3 deg h₀−2≥4. In each case nonzero roots stay simple under X↦bX³ in characteristic zero (with the zero root in the second polynomial also simple). Siegel’s theorem gives only finitely many integral points on y²=F(x) for a squarefree polynomial F of degree at least three. Thus only finitely many x and K arise in each residue class.

The theorem supplies no effective list of all exceptional k. Murthy’s conjecture ranges over all indices r; this proof leaves its truth open.

Source and verification input: [OEIS A087597](https://oeis.org/A087597), [OEIS A040115](https://oeis.org/A040115), and Silverman, *The Arithmetic of Elliptic Curves*, Chapter IX, §4, Theorem 4.3 (hyperelliptic formulation of Siegel’s theorem), [book](https://www.math.ens.psl.eu/~obenoist/refs/Silverman.pdf). This is a written proof, with no Lean formalization claimed.
