# An eight-point counterexample to Schoenfield’s product-order conjecture

Consider the 36 products, including squares, of the decreasing tuple
$$
(318,186,148,127,122,118,115,109).
$$
They are all distinct. **The least integer maximum realizing this strict product order is 318.** Schoenfield’s prescribed maximum for eight points is 307. This disproves his conjecture that the prescribed maximum realizes every strict real product ordering for every tuple size. Schoenfield reported exhaustive checks through size six. The seven-point certificate realizes every ordering at the prescribed maximum 145. Hence eight is the first size at which the conjecture fails. [Schoenfield, A259762](https://oeis.org/A259762) · [Schoenfield’s fixed-maximum census, A237749](https://oeis.org/A237749) · [registered statement](https://github.com/lefttosolve2/open-math-agents/pull/73853) · [seven-point fixed-maximum proof](https://github.com/Mapika/open-math-agents/blob/4902b458d11546a17e142922e1b46bbba6f8489c/research/extremal-pairwise-products/seven.md).

The prescribed maximum is the minimum top of a decreasing positive integer tuple with $x_i x_8>x_{i+1}^2$ for $1\le i<8$. If the bottom is $h$, seven iterations of $v\mapsto 1+\lfloor v^2/h\rfloor$ starting from $v=h$ give the least possible top. The minimum for $1\le h\le307$ is 307, and larger bottoms already exceed 307. In particular the tuple $(307,187,146,129,121,117,115,114)$ gives the upper bound 307 by itself. This extremal calculation is Schoenfield’s, and concerns one ordering.

Write a candidate for the displayed counterexample in decreasing order as $(a,b,c,d,e,f,g,h)$. Its product ordering includes these seven strict comparisons:
$$
f^2<eg,\quad c^2<bf,\quad e^2<df,\quad d^2<ch,\quad b^2<ah,\quad g^2<eh,\quad dh<f^2.
$$
For fixed $h<g<f$, set
$$
E=1+\max(\lfloor g^2/h\rfloor,\lfloor f^2/g\rfloor),\qquad
D=1+\lfloor E^2/f\rfloor.
$$
Every completion has $e\ge E$ and $d\ge D$. Discard the triple if $Dh\ge f^2$. Otherwise set
$$
C=1+\lfloor D^2/h\rfloor,\qquad
B=1+\lfloor C^2/f\rfloor,\qquad
A=1+\lfloor B^2/h\rfloor.
$$
The remaining comparisons force $c\ge C$, $b\ge B$, $a\ge A$. Thus it suffices to check the triples $1\le h<g<f<318$. Each is discarded or gives $A\ge318$. The independent existence check at top 318 is direct multiplication of the 36 products. These two checks establish the exact minimum for this order without using an enumeration of real chambers.

Run `python3 check_obstruction.py` to verify the finite bounds and the exhibited tuple by integer arithmetic. [Laaksonen's eight-mark chamber count](https://www.cs.helsinki.fi/u/ahslaaks/orderings.html) counts possible real orderings; it was used in searching for this example. The proof uses only the seven displayed comparisons.
