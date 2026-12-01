// Build the two admissible prime lists up to B. The verified range B <= 10^9
// makes p^2 fit in uint64_t, with 128-bit intermediates for modular products.
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

using Integer = std::uint64_t;
struct Entry {
    Integer prime;
    Integer order;
};

Integer powerMod(Integer b, Integer e, Integer m) {
    Integer out = 1;
    while (e) {
        if (e % 2) out = static_cast<__uint128_t>(out) * b % m;
        b = static_cast<__uint128_t>(b) * b % m;
        e /= 2;
    }
    return out;
}

void testPrime(Integer p, Integer base, std::vector<Entry>& here,
               const std::vector<Entry>& other) {
    // gcd(p-1, product of all admissible opposite primes).
    Integer remaining = p - 1;
    Integer exponent = 1;
    for (auto entry : other) {
        if (entry.prime > remaining) break;
        if (remaining % entry.prime == 0) {
            exponent *= entry.prime;
            remaining /= entry.prime;
        }
    }
    const Integer residue = p - base % p;
    if (powerMod(residue, exponent, p) != 1) return;
    Integer order = exponent;
    for (auto entry : other) {
        if (order % entry.prime == 0 &&
            powerMod(residue, order / entry.prime, p) == 1) {
            order /= entry.prime;
        }
    }
    // Success justifies squarefree search for this particular prime.
    if (powerMod(p*p - base, order, p*p) == 1) {
        throw std::runtime_error("prime-power lift required at " + std::to_string(p));
    }
    here.push_back({p, order});
}

int main(int argc, char** argv) {
    if (argc != 2) return 1;
    const Integer bound = std::stoull(argv[1]);
    if (bound < 3 || bound > 1000000000) return 1;
    std::vector<bool> composite(bound / 2 + 1);
    for (Integer p = 3; p*p <= bound; p += 2) {
        if (!composite[p / 2])
            for (Integer n = p*p; n <= bound; n += 2*p) composite[n / 2] = true;
    }
    std::vector<Entry> a, b;
    for (Integer p = 3; p <= bound; p += 2) {
        if (composite[p / 2]) continue;
        testPrime(p, 2, a, b);
        testPrime(p, 4, b, a);
    }
    for (const auto& entry : a) std::cout << "A " << entry.prime << ' ' << entry.order << '\n';
    for (const auto& entry : b) std::cout << "B " << entry.prime << ' ' << entry.order << '\n';
}
