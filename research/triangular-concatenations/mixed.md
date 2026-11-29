# A divisible decimal ordering for every triangular row

Write $T(n)=n(n+1)/2$. For every $n\ge1$, the integers $T(n-1)+1,\ldots,T(n)$ can be permuted so that their decimal concatenation is divisible by $n$. Consequently the fallback row of zeros in Murthy's definition is never needed. The permutation minimizing the qualifying concatenated integer has positive entries, so every term of [A096135](https://oeis.org/A096135) and every quotient in [A096136](https://oeis.org/A096136) is positive. The earlier values and brute-force methods on those entries are due to Murthy, Mathar and Howroyd.

The [same-width lemma](proof.md) handles every row of uniform decimal width. In a mixed row, let $w$ be the smaller digit width. The upper endpoint is less than ten times the lower endpoint, since $T(n)=T(n-1)+n<10(T(n-1)+1)$. Thus the two widths are $w,w+1$. Call a most numerous width $d$, let $M\ge n/2$ be its multiplicity, and let $e$ be the other width. The $M$ entries of width $d$ form an interval of integers. We call it $I$.

Write $n=au$, where $a$ contains the full powers of 2 and 5 in $n$ and $\gcd(u,10)=1$. First choose the last two entries of the word so that $a$ divides its value independently of everything preceding them. We have $n\le4^w$. For $w=1$ the lower endpoint is at most 9, giving $n\le4$. For $w\ge2$ and $n>4^w$, the lower endpoint exceeds $16^w/2\ge10^w$, a contradiction. Hence $a\mid10^{2w}$. Choose a last entry $z$ divisible by $a$ and a different penultimate entry $y$ divisible by $a/\gcd(a,10^w)$. Then $a$ divides $z$, $10^{\mathrm{digits}(z)}y$, and $10^{\mathrm{digits}(y)+\mathrm{digits}(z)}$. When $a=1$ any two distinct entries suffice. When $u=1$ and $a>1$, the full row has a multiple of $a$ and at least two multiples of $a/\gcd(a,10^w)$, completing this case. When $u>1$, one has $u\ge3$, and we choose both entries in $I$: its length is at least $3a/2$, so it contains a multiple of $a$ and at least three multiples of $a/\gcd(a,10^w)$ if $a>1$. We apply this construction only to mixed rows with at least two entries of the chosen width and handle all $n<1024$ separately below.

For the rest assume $n\ge1024$ and $u>1$. Set $B=10^d$, $g=\gcd(u,B-1)$ and $h=\gcd(g,9)$. All permutations give concatenations divisible by $h$: powers of ten are 1 modulo $h$, while the sum of the $n$ consecutive entries is divisible by the odd divisor $h$ of $n$.

We use two sets of pairs of positions in the word. All pair endpoints are assigned distinct values of $I$. They have equal decimal width, so swapping any pair preserves all decimal offsets. In particular the changes from disjoint swaps add with no interaction. The last two positions stay fixed throughout.

* For the quotient $m_1=u/g$, use $2\lceil\log_2 m_1\rceil$ disjoint adjacent pairs. The coefficient of the difference of the two entries in each swap, up to sign, is $10^s(B-1)$ for some suffix length $s$. Its gcd with $u$ is $g$.
* For $m_2=g/h$, put $L=2\lceil\log_2 m_2\rceil$. For $L>0$, use a contiguous string of positions $X_1\cdots X_L\,Z\,Y_1\cdots Y_L$ and pair $X_i$ with $Y_i$. Use one entry of width $e$ at $Z$ and width $d$ at all the other positions. The coefficient of the $i$th field swap has absolute value $10^s(10^{dL+e}-1)$. Since $10^d\equiv1\pmod g$ and $\gcd(d,e)=1$, its gcd with $g$ is $\gcd(g,10^e-1)=\gcd(g,9)=h$. Indeed $g$ divides $10^d-1$ and $\gcd(10^d-1,10^e-1)=10^{\gcd(d,e)}-1=9$.

Place these groups immediately before the final two positions, and put all unspecified entries before them. Their suffix lengths are thus fixed by the pattern of widths alone. If a quotient is one, it needs no pairs. The total number of majority values used by both groups and the suffix is at most
$$
F=4\lceil\log_2 n\rceil+8\le n/16 .
$$
Indeed $m_1m_2=u/h\le n$ and the sum of their ceiling logarithms is at most $\lceil\log_2 n\rceil+1$. For $2^k\le n<2^{k+1}$ and $k\ge10$, the last inequality follows from $4(k+1)+8\le 2^{k-4}$ by induction. Thus all these positions fit in $I$.

**Prescribing the swap increments.** Fix one of the two quotients $m>1$, and divide its pair coefficients by $g$ (first group) or $h$ (second group). They are then units modulo $m$. For each $0\le j<\lceil\log_2m\rceil$, take two of its pairs. We prescribe a combined change of $2^j$ modulo $m$ in these divided units, by choosing their four as-yet unused majority values. Both pairs will be swapped together or neither will be swapped.

Here are the details permitting every prescription. Set $D=\lfloor n/3\rfloor$. Every signed nonzero difference $\delta$ with $|\delta|\le D$ can be realized by two still-unused values of $I$, even after any earlier choices. There are $M-|\delta|$ possible ordered pairs and each already used value eliminates at most two of them. Since $M-D\ge n/6>2F$, one survives. Modulo the odd number $m\le n$, the image $A$ of these differences has more than $m/2$ elements. If $2D\ge m-1$ all nonzero classes occur. Otherwise the $2D$ residues are distinct, and $2D>n/2\ge m/2$ for $n\ge1024$. If $v_1,v_2$ are the divided coefficients (including signs), $v_1 A$ and $2^j-v_2 A$ are both larger than half the group, so intersect. Choose corresponding signed differences and then realize each in turn with distinct entries; the same uniform exclusion bound applies after choosing the first pair. This fixes the two-pair switch. Repeating for all $j$ fixes both groups. Fill the remaining positions arbitrarily to form the initial permutation.

Let $C$ be its concatenation. It is already divisible by $h$. Using the binary digits of $-C/h\bmod m_2$, perform the indicated switches of the second group. Their prescribed effects modulo $g$ give a new concatenation $C'$ divisible by $g$. Using the binary digits of $-C'/g\bmod m_1$, perform the indicated switches of the first group to reach a multiple of $u$. The protected suffix still ensures divisibility by $a$. Since $a$ and $u$ are coprime, the resulting concatenation is divisible by $n$.

For $n<1024$ the only mixed rows are $4,14,45,141,447$. Indeed the only decimal thresholds up to $T(1023)=523776$ are $10,100,1000,10000,100000$, and these five rows respectively contain them in their interiors or as their last entry. Witnesses are given below. A swap uses zero-based indices in the ascending row.

| Row | Ordering |
|---|---|
| 4 | 7, 9, 10, 8 |
| 14 | 95, 97, 100, 101, 104, 105, 102, 92, 94, 103, 93, 99, 96, 98 |
| 45 | Ascending |
| 141 | Ascending with positions 0 and 4 exchanged |
| 447 | Ascending with positions 0 and 8 exchanged |

Each remainder is zero by the integer recurrence $r\leftarrow(10^{\mathrm{digits}(x)}r+x)\bmod n$, starting at zero. Combining these finite witnesses with the same-width lemma and the construction above proves the claim.
