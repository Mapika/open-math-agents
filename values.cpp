// Search all common values at most 10^18 in OEIS A076614.
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>

using Integer = std::uint64_t;
constexpr Integer limit = 1000000000000000000ULL;
constexpr unsigned sieve_limit = 8000000;

struct Representation {
    Integer value;
    unsigned exponent;
    unsigned length;
};

std::vector<unsigned> small_primes() {
    std::vector<bool> composite(sieve_limit + 1);
    std::vector<unsigned> primes;
    for (unsigned p = 2; p <= sieve_limit; ++p) {
        if (composite[p]) continue;
        primes.push_back(p);
        for (Integer q = Integer(p) * p; q <= sieve_limit; q += p)
            composite[q] = true;
    }
    return primes;
}

std::vector<Representation> higher_powers(const std::vector<unsigned>& primes) {
    std::vector<Representation> values;
    for (unsigned k = 2; (Integer(1) << k) <= limit; ++k) {
        Integer sum = 0;
        unsigned length = 0;
        for (Integer p : primes) {
            Integer power = 1;
            for (unsigned i = 0; i < k; ++i) {
                if (power > (limit - sum) / p) {
                    power = limit + 1;
                    break;
                }
                power *= p;
            }
            if (power > limit - sum) break;
            sum += power;
            values.push_back({sum, k, ++length});
        }
        assert(length < primes.size());
    }
    std::sort(values.begin(), values.end(),
              [](const auto& a, const auto& b) { return a.value < b.value; });
    return values;
}

void scan_linear(const std::vector<unsigned>& primes,
                 const std::vector<Representation>& powers) {
    constexpr unsigned block_size = 1 << 18;
    Integer sum = 2;
    unsigned length = 1;
    std::size_t next = 0;
    for (Integer lo = 3; ; lo += 2 * block_size) {
        const Integer hi = lo + 2 * block_size;
        assert(hi < Integer(sieve_limit) * sieve_limit);
        std::vector<std::uint8_t> composite(block_size);
        for (Integer p : primes) {
            if (p == 2) continue;
            if (p * p >= hi) break;
            Integer first = std::max(p * p, ((lo + p - 1) / p) * p);
            if (first % 2 == 0) first += p;
            for (Integer i = (first - lo) / 2; i < block_size; i += p)
                composite[i] = 1;
        }
        for (unsigned i = 0; i < block_size; ++i) {
            if (composite[i]) continue;
            const Integer p = lo + 2 * i;
            if (p > limit - sum) {
                std::cout << "linear prefixes " << length << ", last sum " << sum
                          << ", next prime " << p << '\n';
                return;
            }
            sum += p;
            ++length;
            while (next < powers.size() && powers[next].value < sum) ++next;
            for (auto j = next; j < powers.size() && powers[j].value == sum; ++j) {
                std::cout << "collision " << sum << " lengths/exponents "
                          << length << "/1 and " << powers[j].length << "/"
                          << powers[j].exponent << '\n';
            }
        }
    }
}

int main() {
    const auto primes = small_primes();
    const auto powers = higher_powers(primes);
    std::cout << "higher-power prefixes " << powers.size() << '\n';
    for (std::size_t j = 1; j < powers.size(); ++j) {
        if (powers[j].value == powers[j-1].value)
            std::cout << "higher-power collision " << powers[j].value << '\n';
    }
    scan_linear(primes, powers);
}
