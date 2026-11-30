# What remains for S(4,15)

Start with 4 and 15 and take the integer floor plus one at each update. If this orbit has an eventual homogeneous rational linear recurrence, its limiting ratio is a **Pisot unit of degree at least 131**. This implies the same lower bound on recurrence order, however late it starts. Whether a recurrence exists remains open.

* The [backwards-extension argument](../shallit/salem.md) excludes a Salem recurrence for the whole family.
* The [nonunit exclusion](nonunit.md) eliminates all nonunit Pisot numbers in a closed interval around the actual limiting ratio, without a degree bound. All possible nonunit absolute norms here are 2 and 3. The two searches exhaust 1,241,293 and 351 prefixes, respectively. [Independent moment calculation](../four-review/norm-review.md)
* A separate [integer-lattice certificate at degree 130](degree130.md) bounds the degree of the actual limiting ratio if a recurrence exists. It uses a narrower enclosure and a unimodular basis with verified length bounds. [Independent audit](../four-review/degree-review.md)

To reproduce the two tests with python-flint 0.8.0 and assertions enabled, run `python3 nonunit.py --workers 16` and `python3 degree.py 130 23500` from this directory. The worker count is adjustable.
