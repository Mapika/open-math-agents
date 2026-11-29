# No nine in McCarty's product-substring sequence

Dominic McCarty's A381242 greedily selects distinct integers greater than one. No selected number may occur as a decimal substring of a product of two selected numbers, and a number can be used twice in a product. The entry states that 1 and 6 cannot occur as digits, that terms start with 2 or 3, and that multiplying a term by 10 produces another term. McCarty conjectured that 9 cannot occur either. We prove this using an infinite family of mandatory terms and a finite automaton. [Original problem and programs](https://oeis.org/A381242)

**The greedy rule.** The initial terms are 2 and 3 by direct inspection. Every subsequent product, including each square, avoids the two digits 2 and 3. Call a nonnegative integer clean if its usual decimal representation has this property. In particular, 2x, 3x and x² are clean for every selected x. Doubling a digit 1 or 6 gives a final digit 2 or 3 regardless of the incoming carry. A leading 7, 8 or 9 gives 3x a leading 2. A leading significand in [4,4.5) gives 3x the first two digits 12 or 13, and a significand in [4.5,6) gives x² a leading 2 or 3. Hence every term starts with 2 or 3. Conversely, for a new candidate x starting with 2 or 3, cleanliness of x² and of all products with the earlier terms suffices. All substrings that are earlier terms, or x itself, start with one of the forbidden digits.

An arbitrary finite greedy prefix containing 2 and 3 can always be extended. Choose 2·10^N larger than its maximum. Products with old terms are shifts of already clean doubles, and the new square is a shift of 4. Admissibility is hereditary, so a rejected candidate never becomes admissible later. The infinite greedy list therefore agrees with testing successive integers in increasing order.

**Forced shifts.** For every k≥1 the number 2(10^k+1) belongs to the sequence. At its turn every smaller term m is either below 10^k or equals 2·10^k: smaller terms with k+1 digits start with 2, and 2·10^k+1 has the forbidden digit 1. In the first case 2m<10^k because m has leading digit 2 or 3. The product is therefore two nonoverlapping copies of the clean digits of 2m, with possible zero padding. In the second case it is a decimal shift of 4(10^k+1). The candidate's square has digits 4,8,4 at positions 2k,k,0 and zeros elsewhere. Thus all required products are clean.

For any term x, put y=2x. Then (1+10^k)y is clean for every k≥1. Extend the ordinary decimal expansion of y with zeros on both ends. Read two-digit windows as integers, keeping a leading zero when appropriate. If two distinct positions have windows u and v, one of their alignments is realized in y+10^k y by choosing their distance k. The tens digit of the aligned sum is
$$
  \left\lfloor (u+v+c)/10\right\rfloor\bmod 10,
  \qquad c\in\{0,1\}.
$$
Here c is the carry into the units place of the windows. Padding at the least significant end amounts to multiplying by a power of ten before doing the addition. Consequently the two positions are incompatible if **both** possible carries yield 2 or 3. This applies to overlapping windows and to equal windows at distinct positions.

**Finite calculation.** Direct application of the greedy rule through 3272 gives the list
$$
2,3,20,22,28,30,200,202,220,248,280,300,2000,2002,2020,2022,2200,2480,2800,3000,3252,3272.
$$
For any term x, the five multiples 2x,3x,28x,248x,3272x are therefore clean. Removing all trailing zeros from x preserves these requirements, the cleanliness of x², the window restriction and the presence of a 9.

The accompanying finite verifier reads the digits of the stripped number from right to left. It retains the multiplication carries for the five multipliers, the last output digit of 2x, the set of its two-digit windows already encountered, and whether an input 9 has appeared. A short initial state separately checks the last two square digits using only the first two input digits. The first input digit is nonzero. At each step the verifier rejects any forbidden product digit or incompatible new window, then records that window. It can finish after any nonzero most significant digit. At that point all unprinted product carries must be clean and the final carry of the double and its high zero padding must pass the same window tests. Every term with a 9 would give an accepting path. The graph is finite, since each carry is smaller than its multiplier, each window is less than 100 and the other registers have finite ranges.

Breadth-first exhaustion visits 6,336 states, including the initial state, and finds no accepting path. This proves the conjecture for every index. Only the finite greedy prefix and the transition graph are computed. The number of digits and the index of a putative counterexample are unrestricted.
