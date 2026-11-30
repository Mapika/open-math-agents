# The sharp cubic classification for strict downward rounding

Start with $a,ab$ for positive integers $a,b$. At each step take the greatest integer strictly below the square of the current term divided by its predecessor. The orbit stays positive forever and has generating function $(a-x^2)/(1-bx+(b/a)x^3)$ exactly when $a\ge2$ and $a\mid b$. In each such case the least eventual recurrence order is three. [Written proof](cubic.md) · [Independent mathematical check](cubic-review.md)

The [forward proof](StrictCubic.lean) and [converse](StrictCubicConverse.lean) are formalized in Lean 4.33.1 with Mathlib at commit `0df444a360eaa60ab8c11dca51a86af692955474`. `StrictCubic.classification` is the equivalence for all positive parameters. The nonzero Hankel determinant at every index rules out orders one and two at every possible starting index.

To rebuild, set `proof_dir` to the absolute path of this directory and run the following commands from a matching Mathlib/Lake checkout.

```sh
lake env lean -o "$proof_dir/StrictCubic.olean" "$proof_dir/StrictCubic.lean"
lake env sh -c 'export LEAN_PATH="$1:$LEAN_PATH"; lean "$1/StrictCubicConverse.lean" && lean "$1/StrictStatement.lean"' sh "$proof_dir"
```

[Forward theorem audit](strict-review.md) · [Converse and classification audit](converse-review.md)
