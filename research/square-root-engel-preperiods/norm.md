# An integer radicand test on the shorter prefix

The [finite extension test](extension.md) produces candidate integers $j,e$ from a proper prefix with matrix entries $A,B,C,D$. Its radicand check admits a shorter formula. Use the **signed** determinant $\Delta=AD-BC$ and the unscaled parameters $a=2AC$, $b=AD+BC$, $l=b+ax$. At every candidate,
$$
 (A^2-kC^2)(l+j+2\Delta)=4\Delta A^2
$$
is equivalent to the original square test. Thus $A^2-kC^2$ must be a nonzero signed divisor of $4\Delta A^2$, already determined by the shorter prefix and $k$. If a positive common divisor $s$ was removed from $a,b,|\Delta|$ when searching for $j$, multiply the resulting $l$ and $j$ by $s$ before using this formula.

Indeed put $u=Ax+B$, $w=Cx+D$. The candidate satisfies $e=jl-\Delta^2$ and $te=ax(l-j)$. Substituting these twice gives
$$
 e(ut+2Ax)=2A^2xw(l+j-2\Delta),\qquad
 e(wt+2Cx)=2C^2xu(l+j+2\Delta).
$$
Multiplying the source radicand equation $kw(wt+2Cx)=u(ut+2Ax)$ by $e$ and canceling $2xuw>0$ yields the result. Its right side is nonzero because the prefix determinant is the signed product of positive digits.

For a specified integer $k$ and a proper prefix of length at least two, this gives at most one candidate $x$ by ordinary integer division. When the signed divisibility test passes, put $h=4\Delta A^2/(A^2-kC^2)-2\Delta$. A valid candidate obeys $h-b=ax+j$, with $0<j<b<a$. The final strict inequality follows from $B<A$ and $D\le C$ for every such prefix. The quotient and remainder of $h-b$ by $a$ must therefore be exactly $x$ and $j$. The equalities in the finite extension test then determine $e,t,q$. This provides a short test for a proposed individual radicand; it gives no uniform bound on the permitted prefix lengths.
