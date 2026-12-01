# A one-sided prime-factor bound for A219037

Write $k$ for a term of [A219037](https://oeis.org/A219037), so $k\mid 2^k+2$ and $k-1\mid 2^k+1$. If **either** $k/2$ or $k-1$ has no prime divisor exceeding $10^8$, then
$$
k\in\{2,6,66,73786976294838206466\}.
$$
Each of the four belongs to the sequence and satisfies the stated restriction. The empty prime support of 1 is allowed. The restriction on one side permits arbitrary prime divisors on the other. The unrestricted recurrence conjecture remains open.

The familiar forward-closure argument is credited to Li et al. in the OEIS entry. The [LeftToSolve handoff](https://lefttosolve.com/p/oeis-a219037/agent.txt) credits kenja-b and ordinarybob with the prime-order descent and earlier finite searches. We use that descent to exhaust the one-sided smooth cases.

## Prime-power restrictions

Every term is at least two. An odd $k>1$ has even $k-1$, which cannot divide $2^k+1$. For even $k$, the exact exponent of 2 in $2^k+2$ is one. Put $u=k/2$ and $t=k-1=2u-1$. Both are odd, they are coprime, and the two conditions become
$$
u\mid(-2)^t-1,\qquad t\mid(-4)^u-1 .
$$
For an odd prime $p\mid u$, the order $d=\operatorname{ord}_p(-2)$ divides both $p-1$ and $t$. All prime factors of $d$ are smaller than $p$ and occur on the opposite side. Furthermore, $d\mid t$ and $p\nmid t$ give $v_p((-2)^t-1)=v_p((-2)^d-1)$ by the odd-prime lifting-the-exponent lemma. For $p\mid t$, interchange the sides and use base $-4$.

Enumerate primes in increasing order and maintain the two admissible lists. Form $E=\gcd(p-1,\prod q)$ with the product over previously retained primes on the opposite side. All those primes were verified at their own step to have exponent cap one. Thus $d$ must divide $E$. Test whether the corresponding base to exponent $E$ equals one modulo $p$ and, if so, remove factors to obtain its exact order. For every retained prime the base to this exact order differs from one modulo $p^2$, which proves cap one in turn. The two lists have disjoint support, since odd order for $-2$ entails the order of 2 has 2-adic valuation one, while odd order for $-4$ entails valuation two. Updating the two lists successively at the same prime is harmless since $p\nmid p-1$. [Prime sieve](admissible.cpp)

## Enumerating one side

Take each side as the smooth side in turn. Its value $S$ is a product of distinct admissible primes. Let $D$ be the least common multiple of their order labels, taking 1 for the empty product. By the order restrictions, $D$ divides the opposite side. Enumerate possible $D$ by taking successive least common multiples with each label, retaining all earlier possibilities. For each $D$ the eligible primes have label dividing $D$. Every prime $q\mid D$ occurs on the opposite side, so its label divides $S$, forcing those prime factors into $S$. Also, if only one eligible prime has a label divisible by $q$, that prime must occur in $S$. Discard incompatible forced sets.

The unconstrained factors of $S$ are split into two halves. Multiplying the forced part and one product from each half, retain the solutions of $2S\equiv1\pmod D$ for $S=u$, or $S\equiv-1\pmod D$ for $S=t$. Division modulo $D$ is valid since the two admissible lists are disjoint. The code rechecks exact equality with the proposed order lcm, reconstructs the other number via $t=2u-1$, and tests both original modular conditions. No upper bound on the opposite number enters this enumeration. [Support checker](support.py)

The prime tables have 24 entries for $u$ and 38 for $t$. The exact checks after the modular and lcm filters cover 19 and 47 candidates respectively. Each computation returns the four values stated above.

```sh
g++ -std=c++17 -O3 admissible.cpp -o /tmp/a219037-primes
/tmp/a219037-primes 100000000 > /tmp/a219037-primes.txt
python3 support.py /tmp/a219037-primes.txt
```

## Verification

Independent internal review revisited the order descent, including possible prime powers and primes on the unrestricted side. A separate sieve checked all 5,761,454 odd primes up to the bound. A second support enumeration, omitting the unique-supplier pruning, recovered exactly the same four hits by testing the original divisibility conditions. Run the independent Python checker on the table produced above. It requires NumPy. [Independent implementation](review.py)
