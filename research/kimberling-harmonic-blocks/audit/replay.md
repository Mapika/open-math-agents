# Independent integer-arithmetic replay

This verifier independently constructs the ratio intervals from the strict harmonic-sum definition. It uses an integer midpoint and a nonnegative integer radius with denominator $2^{4096}$ for each interval in the coefficient search. It predicts the next coefficient in the integer series directly. Any interval that cannot distinguish a possible terminal Schur parameter stops execution with an error.

From this directory, run the following with Python 3, a C++ compiler and the GMP C++ development library.

```sh
python3 endpoint.py
c++ -O2 -std=c++17 tree.cpp -lgmpxx -lgmp -o tree
./tree ratio-5.txt
./tree ratio-6.txt
./tree ratio-7.txt
```

The output gives the node count at every depth. The three expected pairs (first empty depth, total nodes) are (61, 209506), (53, 60583) and (56, 77274).
