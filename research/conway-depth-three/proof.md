# The limit of Cloitre's depth-three Conway recurrence

Let $A(1)=A(2)=1$ and, for $n\ge3$, let
$$A(n)=A(A^3(n-1))+A(n-A^3(n-1)),$$
where powers on $A$ mean composition. Then $A(n)/n\to\alpha$, where
$\alpha$ is the positive root of $\alpha^3+\alpha=1$. This settles the
convergence conjecture in [Benoît Cloitre's A095769](https://oeis.org/A095769).

Isgur and Rahman established slow growth and generalized Fibonacci anchors
for this family of fixed-depth recurrences and asked about convergence.
Grytczuk gave a word analysis at depth two. Cloitre, Ma and Zhang recently
proved the depth-two limit by decomposing the binary difference word into
runs and Pascal words. We use their Pascal-word replacement identity and
last-occurrence method. The depth-three decomposition below includes two
run lengths per word and uses three successive binary streams.
[Grytczuk (2004)](https://doi.org/10.1016/j.disc.2003.10.022) ·
[Isgur–Rahman (2011)](https://doi.org/10.37236/583) ·
[Cloitre–Ma–Zhang, section on Grytczuk and its word appendix (2026)](https://arxiv.org/abs/2611.15815).

## Frequencies

Write $\Delta A(k)=A(k)-A(k-1)$ for $k\ge2$. These differences are 0 or 1.
Indeed, $t=A^3(n-1)$ increases by zero or one when $n$ increases by one,
as long as the earlier differences have this property. Exactly one of
$t,n-t$ increases by one, so the difference at $n$ copies an earlier one.
Positivity and $A(j)\le j-1$ for $j\ge2$ keep the arguments in range;
the first three terms are $1,1,2$. The resulting nondecreasing sequence is
unbounded, since eventual constancy at $K$ would give $K=A(A^2(K))+K$.

Let $T(k)$ be the last occurrence of $k$, set $T(0)=0$, and put
$\mu(k)=T(k)-T(k-1)$. For $k\ge2$,
$$T(k)=A^2(k)+T(k-A^3(k)). \tag{1}$$
For $k=2$ this is $3=1+2$. For larger $k$ define the right side to be $s$,
and put $z=A^2(k)$ and $v=A^3(k)$. By induction in (1), $s>T(k-1)$:
if $v$ increases then $z$ increases and $k-v$ stays fixed; otherwise
$k-v$ increases and $z$ does not decrease. At $n=T(k)+1$ the recurrence
gives $A(n-z)=k+1-v$, so $T(k)\ge s$. If $T(k)>s$, then
$A(s)=A(s+1)=k$. Applying the recurrence at $s+1$ instead gives
$A(s+1)=v+A(T(k-v)+1)=k+1$. This proves (1).

For $k\ge3$ subtract successive instances of (1). An increase in $v$
outputs $\mu(k)=1$. Otherwise the output is $\mu(k-v)+\Delta A^2(k)$,
where $\Delta A^i(k)=A^i(k)-A^i(k-1)$. The following equivalent rules
describe the inputs for this computation as $k$ traverses an interval.

* Read one bit $U=\Delta A(k)$. If it is 1, read the next bit of the
  difference word at the indices $A(k)$ (stream $Z_1$). The resulting
  bit $\Delta A^2(k)$ is 1 precisely when both bits are 1.
* When $\Delta A^2(k)=1$, read the next bit at the indices $A^2(k)$
  (stream $Z_2$). If that bit is 1, output 1. If it is zero, consume
  the next entry from the stream of frequencies at $k-v$ and output that
  entry plus one. When $\Delta A^2(k)=0$, consume the next such frequency
  and copy it unchanged.

The frequency stream advances exactly when $k-v$ increases.

## The depth-three word

Take $g_0=1,g_1=2,g_2=3$ and $g_r=g_{r-1}+g_{r-3}$ thereafter.
For an integer $l\ge2$, let $r=l+2$. The differences on
$(g_r,g_{r+1}]$ form the word
$$
S_l=\prod_{j=\lfloor l/3\rfloor}^{0}
    1^{R(m,j)} W(m,j),\qquad
m=l-2j,\qquad R(m,j)=\binom{m-1}{j}+\binom{m-2}{j},                 \tag{2}
$$
in decreasing $j$ order. We also have $T(g_{r-1})=g_r$.

Here $W(m,0)=0$, $W(m,m)=1$ for $m\ge1$, and
$W(m,j)=W(m-1,j)W(m-1,j-1)$ for $0<j<m$. Binomial coefficients with
a negative upper index or an index outside $0\le j\le m$ are zero;
out-of-range words are empty. A Pascal word has length $\binom mj$ and,
for $m\ge1$, $\binom{m-1}{j-1}$ ones. For $j\ge1$, $V(m,j)$ records the
lengths of the consecutive groups consisting of a 1 and its following
zeros in $W(m,j)$. Thus $V(m,1)=[m]$ and $V(m,m)=[1]$.

We recall the Pascal replacement identity from Cloitre–Ma–Zhang. For
$m\ge2$, $1\le j\le m$, scan $W(m-1,j-1)$. Output 1 at every 1; for
its successive zeros output the successive entries of $V(m-1,j)$ plus
one. This gives $V(m,j)$. At $j=1$ there is one zero and the result is
$[m]$. At $j=m$ there is one 1 and the result is $[1]$. For an interior
index split the input as $W(m-2,j-1)W(m-2,j-2)$; the first component has
$\binom{m-3}{j-1}$ zeros and consumes exactly the entries of $V(m-2,j)$.
Applying the identity one row lower to both components and concatenating
proves it. For the single row-three interior case $m=3,j=2$ the input
$10$ produces $[1,2]$ directly.

Let $\nu_l$ be the list built from the blocks $1^{R(m,j)}V(m,j)$ for
$j\ge1$, in the same order, followed by $[1,2]$. Replacing each entry $b$
by $10^{b-1}$ gives (2); in particular the last two entries give $110$.
We prove that $\nu_l$ is the list of frequencies $\mu(k)$ for
$g_{r-1}<k\le g_r$. The starting cases $r=4,5,6,7$ follow by the
defining recurrence. Their difference words are respectively
$110$, $1110$, $110110$ and $111100110$. The respective right endpoints
are $9,13,19,28$ and the next difference after each endpoint is 1
(as is the difference just after the initial left endpoint 6).
These checks give the required last-occurrence endpoints as well.

In the induction step $r\ge8$. The successive binary inputs to the
frequency rule are $U=S_{l-1}$, $Z_1=S_{l-2}$ and $Z_2=S_{l-3}$.
Indeed, the preceding endpoint identities give
$A(g_i)=g_{i-1}$ at the required indices, and each application of $A$
crosses those integer ranges with unit increments. The frequency input
is $Q=\nu_{l-1}$ because $k-A^3(k)$ advances from
$g_{r-1}-g_{r-4}=g_{r-2}$ to $g_r-g_{r-3}=g_{r-1}$.

For each $j\ge1$ the corresponding input pieces are as follows. Write
$C(b,i)=\binom bi$. The superscripts on 1 are run lengths.
$$
\begin{array}{c|l}
U & 1^{C(m-2,j)}\ W(m-1,j)\ 1^{C(m-1,j-1)}\\
Z_1 & W(m-2,j)\ 1^{C(m-2,j-1)+C(m-1,j-1)}\\
Z_2 & 1^{C(m-3,j-1)+C(m-2,j-1)}\ W(m-1,j-1)\\
Q & 1^{C(m-3,j)+C(m-2,j)}\ V(m-1,j).
\end{array}                                                       \tag{3}
$$
To see the group boundaries, the $U$ piece places part of the run at
$j$ before its word, and borrows the first $C(m-1,j-1)$ ones from the run
at $j-1$. The remainder of that run is exactly the beginning of the next
piece of $U$, since its $m$ increases by two. The $Z_1$ piece takes its
word at $j$ and the whole run at $j-1$. The $Z_2$ piece is the whole block
at $j-1$, and $Q$ uses its whole block at $j$. Summing over all $j\ge1$
with empty out-of-range words handles a truncated first piece as well.

During the first run of $U$, we read all of $W(m-2,j)$ in $Z_1$.
Its ones read initial ones from $Z_2$, and its zeros copy initial ones
from $Q$. The counts consumed from those streams are $C(m-3,j-1)$ and
$C(m-3,j)$, respectively. During $W(m-1,j)$ in $U$, each of its
$C(m-2,j-1)$ ones reads a 1 from each of $Z_1,Z_2$, and each of its
$C(m-2,j)$ zeros copies a 1 from $Q$. These two phases output exactly
$R(m,j)$ initial ones. During the final run in $U$, all the remaining
$Z_1$ bits are 1, so the $Z_2$ word $W(m-1,j-1)$ and the supply
$V(m-1,j)$ in $Q$ give $V(m,j)$ by the replacement identity. This
accounts for every bit in (3). At the $j=0$ boundary the unused $U$ is
$10$, the unused $Z_1$ is $0$, $Z_2$ is empty, and the unused $Q$ is
$[1,2]$. The rules copy $[1,2]$, as required.

For completeness, $D_l=\sum_j C(l-2j,j)$ counts tilings of a segment of
length $l$ by tiles of lengths 1 and 3, with $j$ long tiles. Thus
$D_0=D_1=D_2=1$ and $D_l=D_{l-1}+D_{l-3}$, giving $D_l=g_{l-2}$ for
$l\ge2$. The length of (2) is $D_l+D_{l-1}+D_{l-2}=g_l$ for $l\ge4$,
which is $g_{r+1}-g_r$. Since $T(g_{r-1})=g_r$, gap decoding the
frequencies just constructed yields exactly the differences through
$T(g_r)=g_{r+1}$. This closes the induction.

## Convergence between the anchors

Put $B_j=C(l-2j,j)$ for $0\le j\le\lfloor l/3\rfloor$. On its support,
the ratio of successive positive terms is
$$
\frac{B_{j+1}}{B_j}=
 \frac{l-3j}{l-2j}
 \frac{l-3j-1}{l-2j-1}
 \frac{l-3j-2}{j+1}.
$$
It decreases with $j$. When $j/l\to x\in(0,1/3)$ it tends to
$f(x)=(1-3x)^3/[x(1-2x)^2]$, strictly decreasing from infinity to zero.
Let $x_0$ denote its unique level 1. Under the probability weights
$B_j/D_l$, $j/l$ converges in probability to $x_0$. In detail, for any
sufficiently small $\epsilon>0$, at and beyond
$(x_0+\epsilon/2)l$ the successive ratios are bounded above by a constant
less than 1. Hence the mass beyond $(x_0+\epsilon)l$ divided by $D_l$
tends to zero, by the geometric-series bound. The lower tail follows by
the inverse ratios. A mode $j_l$ satisfies $j_l/l\to x_0$ by the same
ratio bounds. For any fixed $K$ its $K$ neighbors on the right have
$B_{j_l+i}/B_{j_l}\to1$ for $0\le i\le K$, so
$\limsup\max_j B_j/D_l\le1/(K+1)$. Thus the maximum relative mass
also tends to zero.

For a block of (2) the length is $R+B_j$ and the number of ones is
$R+C(m-1,j-1)$. Set $\delta=(1-3x_0)/(1-2x_0)$. At $j/l\to x_0$,
$C(m-1,j)/B_j\to\delta$, $C(m-2,j)/B_j\to\delta^2$ and
$C(m-1,j-1)/B_j\to1-\delta$. The defining equation for $x_0$ gives
$\delta^3=x_0/(1-2x_0)=1-\delta$, so $\delta=\alpha$. Consequently the
central blocks' proportions of ones tend to
$(1+\delta^2)/(1+\delta+\delta^2)=\alpha$.
All block lengths are at most $3B_j$. Concentration therefore gives that
the sum of the absolute discrepancies between block one counts and
$\alpha$ times their lengths is $o(D_l)$. Explicitly, on
$|j/l-x_0|\le\epsilon$ the normalized counts are rational functions of
$j/l,1/l$, uniformly continuous near $(x_0,0)$; take $l\to\infty$ then
$\epsilon\downarrow0$. The complementary mass tends to zero. The
unfinished block in any prefix adds at most $3\max B_j=o(D_l)$.
Thus every prefix of the difference word has discrepancy $o(D_l)$,
uniformly over its length.

The anchor ratios satisfy $g_{r-1}/g_r\to\alpha$: the generating function
of $D_l$ is $1/(1-z-z^3)$, whose unique least-modulus pole is the simple
positive root $\alpha$. The triangle inequality shows uniqueness on that
circle, since $z$ and $z^3$ must both point in the positive real direction.
At $g_r$, $A(g_r)=g_{r-1}$. Throughout $g_r<n\le g_{r+1}$ the uniform
prefix bound now gives $A(n)-\alpha n=o(g_r)$, since $D_l\le g_r$.
The claimed limit follows.
