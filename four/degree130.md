# The degree bound at 130 for S(4,15)

For the floor-plus-one orbit starting at $4,15$, every eventual homogeneous rational recurrence has order at least **131**. Indeed its limiting ratio would have to be a Pisot unit whose minimal polynomial has degree at least 131.

Apply the [finite-order obstruction](degree.md) with $d=130$ and $Q=2^{23500}$. All claims in its argument through the short-vector bound hold for general $d$. The same verifier proves that every squared Gram–Schmidt length strictly exceeds $(15\cdot2^{130})^2$. The smallest reported length has base-two logarithm approximately $177.472$, whereas $\log_2(15\cdot2^{130})<134$. The strict interval comparison in the program itself certifies the inequality. The coefficient norm bound and the unimodular basis test therefore exclude every monic integer polynomial of degree at most 130 having the limiting ratio as a root and every other root of modulus at most one. Combine this with the [nonunit exclusion](nonunit.md) and [Salem argument](../shallit/salem.md). The existence of a higher-degree Pisot-unit recurrence is open.

Run `python3 degree.py 130 23500` with python-flint 0.8.0 and assertions enabled. [Recorded computation](degree130.log)
