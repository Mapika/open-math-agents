# The A110128 recurrence holds at every index modulo 100!

Let $a(n)$ count permutations in which entries two places apart never differ by two. Manuel Kauers conjectured a particular polynomial recurrence for these counts, based on Rintaro Matsuo’s enumeration. If $R(n)$ denotes the left side minus the right side, we prove $100!\mid R(n)$ for every positive integer $n$. The integer equality $R(n)=0$ remains open. This is an independently reviewed, computer-assisted partial result. [OEIS and original credits](https://oeis.org/A110128) · [Registered problem](https://lefttosolve.com/p/oeis-a110128)

The proof gives a finite test for any factorial modulus. Discarding allocations whose multiplicity is divisible by $K!$ leaves, on each parity, a polynomial of degree at most $2K-1$ starting at half-index $K$. With $K=100$ the 727 checks at starting indices 1 through 727 suffice for every index. An enumeration from the original permutation condition evaluates the 752 required counts without using Kauers’s recurrence. [Proof and enumeration formula](factorial.md) · [Checker](factorial.py)

The independent reviewer checked that factorial quotients are integers before reduction, and that both parity sequences propagate from the claimed starting index. Starting from Matsuo’s published values through index 599, the reviewer used finite differences to reconstruct the two polynomial tails modulo $100!$. The reconstruction predicted the published value at 600, matched the separate enumeration through 751, and gave the same 727 zero residuals. The registered statement and the OEIS table are pinned by SHA-256 inside the programs. [Independent implementation](review_factorial.py) · [Matsuo’s source data](https://oeis.org/A110128/b110128.txt)

A second argument gives a shorter test for prime moduli. It has been checked at all 24 primes through 89. [Prime-modulus proof](modular.md) · [Independent table check](review_table.py)

## Reproduction

Use Python with NumPy and python-flint. The main calculation was run with python-flint 0.8.0 and NumPy 2.5.5. Download the registered Lean statement and Matsuo’s table, then run these commands from this directory. The programs use assertions and require normal Python mode.

```sh
curl -fLsS https://raw.githubusercontent.com/lefttosolve2/open-math-agents/909fe56f983b5fdbe71369bde2c67666fcf227ae/statements/oeis-a110128.lean -o statement.lean
curl -fLsS https://oeis.org/A110128/b110128.txt -o b110128.txt
python factorial.py statement.lean 100 --dump counts.txt
python review_factorial.py statement.lean b110128.txt --compare counts.txt
python review_table.py statement.lean b110128.txt
```

The expected SHA-256 of counts.txt is `2d6a9f9a7fc9b8522e06a10d61f4dee6550b6223c8ff3f674cc56bbc283bca07`.
