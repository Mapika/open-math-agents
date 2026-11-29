# The error of Cloitre's 2-Golomb sequence is unbounded in both directions

In Benoit Cloitre's 2-Golomb sequence \(a(1),a(2),\ldots\), run \(k\) has length \(A(k)=\sum_{i\le k}a(i)\). Write \(B(k)=\sum_{i\le k}A(i)\), with all sums starting at 1 and \(B(0)=0\). Thus \(a(n)=k\) precisely for \(B(k-1)<n\le B(k)\). Let
\[
 r=\sqrt2-1,\quad p=2+r=1/r,\quad D=(1+r)(2+r)=2+\sqrt2,\quad
 C=D^{1/D},\quad K=C/D=C^{-p},\quad M(x)=Cx^r .
\]
The [2003 conjecture](https://oeis.org/A088519) says \(a(n)=M(n)+O(1)\). We disprove it. In fact for each sign there are arbitrarily large \(n\) such that
\[
 \pm (a(n)-M(n))\ \ge\ c\,\frac{n^r}{(\log n)^{\log_p 8}}
\]
with an absolute \(c>0\). The result concerns the sequence in [the registered statement](https://github.com/lefttosolve2/open-math-agents/pull/73860). The leading equivalent recorded by Cloitre is compatible with this lower bound.

Existence and uniqueness on positive indices follow by taking \(a(1)=1\) and \(a(2)=2\), hence \(B(1)=1,\ B(2)=4\). For \(j\ge3\), the previously constructed endpoints reach at least \(j\), since each run has positive integer length and \(B(2)=4\). Set \(a(j)\) to the index of the first previous endpoint at least \(j\) and append \(B(j)=B(j-1)+A(j-1)+a(j)\). The endpoints increase to infinity, so this defines the nondecreasing sequence with the required property. In particular the universally quantified statement does have an instance.

The short OEIS data table differs from its defining recurrence at positions 56, 75 and 97. It gives 7, 8 and 9 there. The recurrence gives 8, 9 and 10, since the corresponding preceding endpoints are 55, 74 and 96. Both the question and this proof use the stated run lengths, as does the LeftToSolve registration.

## One band forces a band of the opposite sign

Suppose \(0<\delta\le10^{-4}\) and \(L\ge100/\delta\). Suppose throughout the integers in \([L,U]\) either \(a(i)\le(1-\delta)M(i)\) or \(a(i)\ge(1+\delta)M(i)\). Assume the next interval defined below is nonempty and that \(\lceil L\rceil\le U\). Set
\[
 b=L(64/\delta)^{5/7},\qquad L'=K(2b)^p,\qquad U'=K(U/2)^p.
\]
Throughout the integers in \([L',U']\) the opposite inequality holds with margin \(\delta/8\).

Indeed \(B(m)=\sum_{i=1}^m(m+1-i)a(i)\). Two comparisons of sums of increasing powers with their integrals give
\[
 m^p/D\le\sum_{i=1}^m(m+1-i)i^r\le(m+2)^p/D .
\]
For instance sum the bounds \(j^{r+1}/(r+1)\le\sum_{i=1}^j i^r\le(j+1)^{r+1}/(r+1)\) and integrate once more. For integers \(b\le m\le U\) we may extend the band estimate to this full weighted sum at a cost of at most \(2CmL^{1+r}\) in the needed direction. For a lower bound discard the missing positive terms with \(i<L\). For an upper bound use monotonicity, \(a(i)\le a(\lceil L\rceil)\le C\lceil L\rceil^r\le 2CL^r\) there. Thus this cost divided by \(K m^p\) is at most \(2D(L/m)^{1+r}\le8(L/m)^{7/5}\le\delta/8\). Also \((1+2/m)^p\le 1+10/m\) for \(m\ge10\), by the binomial bound with exponent 3, and \(10/m\le\delta/10\). Accordingly \(B(m)\le(1-\delta/2)Km^p\) in the first case and \(B(m)\ge(1+\delta/2)Km^p\) in the second.

For an integer \(n\) in the proposed new interval set \(x=M(n)\). Then \(2b\le x\le U/2\) and \(Kx^p=n\). In the first case take \(m=\lfloor (1+\delta/8)x\rfloor\). We have \(b\le m\le U\) and \(B(m)<n\) since \((1-\delta/2)(1+\delta/8)^p<1\) by taking logarithms and using \(p<5/2\). Hence \(a(n)\ge m+1>(1+\delta/8)x\). In the second case use \(m=\lfloor(1-\delta/8)x\rfloor\). Because \(x\ge24/\delta\), \(m\ge (1-\delta/6)x\ge b\) and \(m\le U\). Bernoulli's inequality gives \((1+\delta/2)(1-\delta/6)^p\ge(1+\delta/2)(1-p\delta/6)>1\). Thus \(B(m)>n\) and \(a(n)\le m\le(1-\delta/8)x\).

## Initial band and indefinite iteration

The certified initial data are
\[
 L_0=2^{54},\qquad U_0=2^{90},\qquad \delta_0=10^{-4},\qquad
 a(n)\ge (1+\delta_0) C n^r\quad(L_0\le n\le U_0).
\]
A reproducible [interval certificate](seed.py) uses the exact construction to build endpoints through run 100,000. At any stored endpoint \(t\) it saves the integer sums \(P(t)=\sum_{i\le t}a(i)\) and \(Q(t)=\sum_{i\le t}i\,a(i)\). For \(t=B(j-1)<m\le B(j)\), with \(h=m-t\), it calculates
\[
 B(m)=(m+1)P(t)-Q(t)+jh(h+1)/2.
\]
This uses constant runs and integer arithmetic. Binary inversion of these values at \(L_0,U_0\) gives the run indices 7,755,272 and 239,067,047,871. To certify a block of indices \(k,\ldots,s\), the program checks \(k>(1+\delta_0)C B(s)^r\). Thus every integer in all these runs is covered. Successive blocks have \(s=\min(k+\lfloor k/20000\rfloor,\text{last})\) and restart at \(s+1\). The 206,702 rigorous comparisons are done by Arb ball arithmetic; the smallest ratio lower bound exceeds 1.00018.

Now put \(\delta_j=10^{-4}8^{-j}\) and iterate the real endpoints above. If \(W_j=\log(U_j/L_j)\), their exact recurrence gives
\[
 p^{-j}W_j=W_0-\sum_{i=0}^{j-1}r^i\left(\log 4+\tfrac57\log(640000)+\tfrac57i\log 8\right).
\]
The infinite sum is less than 21: use \(r<5/12,\ \log4<1.4,\ \log(640000)<13.4,\ \log8<2.1\) in the two geometric sums. Meanwhile \(W_0=36\log2>24\). Hence \(W_j>3p^j\) for all \(j\). Also \(K>1/4\) and \(2^p>4\), so \(L_{j+1}\ge L_j^p\ge L_j^2\), in particular \(L_j\ge100/\delta_j\). Every band contains integers and the transfer applies at every step.

Take \(n_j=\lceil L_j\rceil\). The bands give opposing signs at consecutive levels and \(|a(n_j)-C n_j^r|\ge 10^{-4}8^{-j} C n_j^r\). Since \(\log n_j\ge p^j\log L_0\), this yields the claimed logarithmic denominator and diverges along both parities of \(j\). Finite numerical errors alone would not refute an unspecified big-O constant; indefinite band propagation is what proves the disproof.

For the classical Golomb sequence the size and oscillation of the error were studied by Vardi, Pétermann and Rémy. It has one summatory operation in its run endpoints. Here the second summation produces the exponent \(\sqrt2-1\) and the kernel \(m+1-i\). [Classical Golomb references](https://www.numdam.org/item/?id=JTNB_1999__11_1_211_0)
