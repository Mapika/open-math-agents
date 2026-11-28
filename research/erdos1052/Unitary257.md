# A necessary condition for the assigned z=257 branch

Let n be unitary perfect and suppose 257 is the unique odd prime whose square divides n. Write e=v_257(n) and assume 32 divides e. For every odd prime q other than 257 dividing n, q is a simple prime component, and its q+1 is a factor in the product σ*(n)=2n. Consequently 9 cannot divide q+1, two distinct such components cannot both have q+1 divisible by 3, and any odd prime p other than 257 dividing q+1 is itself simple in n. Also every odd prime q≠257 dividing 257^e+1 is a simple component.

Set k=v₂(e) and put e=2^k t with t odd. Then 257^(2^k)+1 divides 257^e+1. The table records an odd prime q dividing that factor. An arrow from r to s means s divides r+1. Where the same prime 3 is reached along two different final edges, the balance product would contain 9. The notation ending in 9 means direct divisibility of that component's successor by 9.

|k|q|contradiction|
|---:|---:|---|
|5|65537|65537 → 9|
|6|769|769 → 11 → 3 and 769 → 5 → 3|
|7|7681|7681 → 167 → 3 and 7681 → 23 → 3|
|8|25601|25601 → 17 → 9|
|9|40961|40961 → 6827 → 3 and 40961 → 3|
|11|114689|114689 → 5 → 3 and 114689 → 3|
|12|319489|319489 → 743 → 3 and 319489 → 5 → 3|
|14|163841|163841 → 47 → 3 and 163841 → 3|
|16|786433|786433 → 35747 → 9|

For arbitrary k, the odd part (257^e+1)/2 is 1 modulo 3 and contains at most one simple prime congruent to 2 modulo 3. It is squarefree: its prime divisors are odd, different from 257, and their exponents in 2n are at most one. Consequently every prime divisor of that odd part is 1 modulo 3. The initial factor of 2 is essential: 257^e+1 is 2 modulo 3, but the class-2 prime furnished by that congruence can be 2 itself.

These facts do not yield a uniform estimate on v₂(n) in the unrestricted branch. The parent reduction explicitly excludes this case from its general pinning estimate, because 2^8+1 equals the repeated prime itself.

The problem is H3 of [reduction 33850](https://github.com/lefttosolve2/open-math-agents/pull/33850) for [Erdős 1052](https://www.erdosproblems.com/1052). Graham's theorem treats the squarefree odd part. The reduction isolates the exceptional prime 257. The obstruction uses only the unitary divisor identity and the single repeated odd prime hypothesis. In particular, the nine exclusions imply that 1024 divides the positive exponent e in this branch.

An independent internal review recomputed the multiplicative orders and factored the successors recursively. Each initial prime has order exactly 2^(k+1) for the base 257. Counting each simple prime component once still forces a factor of 9 in the unitary divisor sum for every listed k. The accompanying Python file verifies the individual certificates with integer arithmetic.
