# An explicit common exception to all six mixed representations

The [10,099-digit integer](counterexample.txt) is not a sum of two integer squares and two shifts from the union of the Catalan, central-binomial and adjacent-binomial sequences. Either shift may come from any of the three sequences, with repetition allowed. This example accompanies the [counting theorem](SimultaneousExceptions.md).

The integer is the least nonnegative simultaneous solution of the [1,306 congruences](congruences.json). Its decimal digits, without a final newline, have SHA-256 digest `084d583dce52933f0bbfa81fd533679f394a5c70740b40fcceea362c0daec147`. No minimality among counterexamples is claimed.

## Reproducing the certificate

Use Python 3.9 or later with NumPy and run the following in this directory.

```sh
python verify_mixed.py
```

The verifier builds the three sequences by exact integer arithmetic. Their largest possible indices are 16,783 for Catalans and 16,776 for each binomial sequence. Removing repeated shift values leaves 50,334 choices and 1,266,780,945 unordered pairs. This count includes pairs whose sum exceeds the candidate.

For each pair, the verifier excludes the difference between the proposed integer and the two shifts. Its residue modulo 65,536 suffices if its odd part is determined to be 3 modulo 4. This excludes a sum of squares because dividing an even sum of two squares by two again gives a sum of two squares, and squares modulo four are zero or one. The test retains ambiguous residues. The remaining 10,881,283 pairs have a difference divisible exactly once by one of 1,305 distinct primes congruent to 3 modulo 4. Such a prime divides both square roots if it divides the sum of their squares.

An independent implementation used all three labeled shifts through index 18,000. Its larger enumeration excluded all 1,458,189,006 unordered labeled pairs. It checked the binary test against the complete set of sums of square residues modulo 65,536 and independently reconstructed the decimal integer.

NiuVector previously gave individual counterexamples for the Catalan and central-binomial conjectures, and DCLXAI gave one for the adjacent-binomial conjecture. The certificate here tests all six mixed choices on the same integer. The earlier Catalan certificate also uses binary and odd-prime obstructions. [Sun’s original question](https://mathoverflow.net/questions/301581) · [NiuVector, Catalan](https://github.com/NiuVector/A303543-Counterexample) · [NiuVector, central-binomial](https://github.com/NiuVector/A303540-Counterexample) · [DCLXAI, adjacent-binomial](https://github.com/DCLXAI/a303639-counterexample)
