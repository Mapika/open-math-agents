# Tournaments with prescribed minimum transitive domination number

For a finite nonempty tournament T, let t(T) be the least size of a transitive set that out-dominates every vertex outside it. Such sets exist: pick any vertex v, retain it and continue recursively on its in-neighbors. All subsequently chosen vertices point to v; any discarded out-neighbor was already dominated.

**For every positive k there is a tournament on 3^(k−1) vertices with t(T)=k.** In these examples three vertices always suffice when the domination set is allowed to contain a cycle. The question was posed by pi66 in 2019. Duncan and Jacobson's construction already answers the existence question. In Theorem 3 as reproduced by Reid, McRae, S. M. Hedetniemi and S. T. Hedetniemi, the unique minimum ordinary dominating set has size k. Its vertices other than the distinguished sink can be oriented arbitrarily. Orient them transitively and the whole set is transitive. The same paper describes the first nontrivial triangle composition C[C]. Below we use iterated compositions to calculate the constrained minimum while keeping ordinary domination at most three. [Original question](https://mathoverflow.net/questions/332658/minimum-transitive-dominating-subtournament) · [Reid et al., Theorem 3 and Figure 1, p. 163](https://ajc.maths.uq.edu.au/pdf/29/ajc_v29_p157.pdf)

## The product formula

For finite nonempty tournaments T and U form the lexicographic product T[U] by replacing each vertex of T with a copy of U. Orient edges between different copies according to T. Then

$$t(T[U]) = t(T)+t(U)-1.$$

Indeed, let S be any transitive dominating set in the product and P the set of copies that it meets. One representative per copy induces exactly T restricted to P, so P is transitive. P dominates T: if a copy is disjoint from S, one of its vertices must be dominated from a different copy meeting S. Since P is nonempty and transitive, it has a unique source p, a vertex pointing to every other member of P. No selected vertex outside the copy at p can dominate anything inside it. Consequently S contains a transitive dominating set of U in that copy, and at least one vertex in each other selected copy. This gives the lower bound.

Conversely, choose a minimum transitive dominating P in T and its source p. Put a minimum transitive dominating set of U in the copy at p and one arbitrary vertex in each other copy of P. Concatenate the transitive orders of the selected copies in the order of P. Every empty copy is dominated through P; every non-source copy of P is dominated from p; and the copy at p is dominated internally. This gives equality.

The directed triangle C has t(C)=2. Starting with the one-vertex tournament and repeatedly replacing it by C[T] therefore increases t by exactly one at each step and triples the number of vertices. Moreover, for every nontrivial member of this family, selecting one vertex in each of the three top-level copies gives an ordinary dominating set: the selected vertex in the preceding copy points to every vertex in the next. The case k=1 uses the single vertex.

The accompanying Lean proof verifies the precise yes/no question by implementing the directed-triangle construction and separately proving the two bounds for each induction step. The product formula above applies to arbitrary finite nonempty factors.
