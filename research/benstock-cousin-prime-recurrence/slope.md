# A finite-prefix bound for Benstock’s recurrence

Let $d_n=a(n)-a(n-1)$ and $h_n=a(n-1)-2n-10$, for $n\ge2$, in Joseph Benstock’s sequence [A213536](https://oeis.org/A213536). For any even integer $M\ge4$ and any $n\ge2$,
$$
  \bigl(d_i\mid M\text{ for }2\le i<n\bigr)
  \quad\Longrightarrow\quad 0\le h_n\le M-4 .
$$
In particular, finite record differences are equivalent to bounded $h_n$. If there are finitely many records, $a(n)=2n+O(1)$, so every eventual period of the differences has mean exactly 2.

The recurrence gives $h_2=0$ and $h_{i+1}=h_i+d_i-2$. The parities satisfy $h_i\equiv i\pmod 2$ and each $d_i$ is odd. Indeed, when $i$ is even the first gcd argument $i+5$ is odd; when $i$ is odd the other argument $a(i-1)$ is odd by induction. Thus $h_i$ decreases by at most one. At zero, $i$ is even and $d_i=i+5$, so $h_i\ge0$ for all $i$.

Put $g_i=M-h_i$. Its initial value is at least four, $g_i\equiv i\pmod 2$, and $g_{i+1}=g_i-d_i+2$. If $i$ is even, then $d_i$ divides $a(i-1)-2(i+5)=h_i$ and hence divides $g_i$. For even $g_i\ge4$, its positive odd divisor $d_i$ is strictly smaller than $g_i$. It cannot equal $g_i-1$ since any common divisor of consecutive integers divides one. Consequently $d_i\le g_i-2$. If $i$ is odd, then $d_i$ divides $a(i-1)-2(i+1)=h_i+8$, hence $g_i-8$. An odd $g_i\ge4$ is either 5, 7 or at least 9. In all three cases $0<|g_i-8|\le g_i-2$, again giving $d_i\le g_i-2$. Induction yields $g_n\ge4$ as claimed.

For $n>2$ this applies with twice the least common multiple of the observed increments since $d_2=7$. If all increments are at most $B$, take $M=2(B+2)!$ once and for all. Conversely, if $0\le h_n\le C$, then $d_n=h_{n+1}-h_n+2\le C+2$. A sequence of natural numbers has finitely many strict records exactly when it is bounded. Hence the two boundedness conditions are equivalent and $a(n)=2n+O(1)$ follows. On a periodic tail of period $T$, if $D$ is the sum of one period, then $a(n+rT)=a(n)+rD$; boundedness of $a(j)-2j$ for every $j$ forces $D=2T$.

This exact-slope obstruction strengthens the earlier lower bound $D/T\ge2$ from nonnegativity of the lag. The two-shift twin-prime problem studied by [Shevelev](https://arxiv.org/abs/0911.5478) uses different arguments for its gcd recurrence. The possible existence of a bounded tail of mean two in Benstock’s sequence remains open.
