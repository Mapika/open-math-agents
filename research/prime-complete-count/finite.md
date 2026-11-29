# Repeated prime gaps through the unsigned 64-bit range

There are 2,537,665 integers from 2 through 18,446,744,073,709,551,615 whose prime divisors are precisely an initial segment of the primes. Exactly four pairs lie in the same open interval between consecutive primes.

| Previous prime | First integer | Second integer | Next prime |
|---:|---:|---:|---:|
| 31 | 32 | 36 | 37 |
| 89 | 90 | 96 | 97 |
| 479 | 480 | 486 | 487 |
| 4603 | 4608 | 4620 | 4621 |

The four pairs are those already recorded in the source conjecture. Both members of any additional pair must exceed this tested range, except possibly for a gap crossing its top endpoint. The program checks every pair whose two members are within the range. [A394258](https://oeis.org/A394258) · [A396456](https://oeis.org/A396456).

The C++ program enumerates positive prime-exponent vectors of every possible support size, sorts their products, and tries every odd integer strictly between each consecutive pair until it finds a prime. Every member greater than 2 is even. Any prime gap containing at least two of the enumerated integers contains an adjacent pair in their sorted order. The first twelve prime bases in the strong Miller–Rabin test suffice throughout this interval, and modular products use 128-bit intermediates. [Sorenson and Webster](https://doi.org/10.1090/mcom/3134).

The Python and PARI/GP replay builds the integers by extending their ordered prime factorization one factor at a time. For each of the 2,537,664 neighboring pairs its GP loop finds the first probable prime above the left endpoint, proves it prime with isprime, and compares it with the right endpoint. This reproduces all four pairs. The computations and endpoint criteria received an independent internal replay. The asymptotic count is proved separately in count.md.
