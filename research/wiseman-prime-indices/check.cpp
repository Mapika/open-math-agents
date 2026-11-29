// Reconstruct both greedy sets by deciding membership in increasing order.
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <vector>

int main() {
    constexpr int limit = 10000000;
    std::vector<int> factor(limit + 1), index(limit + 1), primes;
    for (int n = 2; n <= limit; ++n) {
        if (!factor[n]) {
            factor[n] = n;
            primes.push_back(n);
            index[n] = primes.size();
        }
        for (int p : primes) {
            if (p > factor[n] || p > limit / n) break;
            factor[p * n] = p;
        }
    }
    for (bool distinct : {false, true}) {
        std::vector<std::uint8_t> count(limit + 1);
        int accepted = 1;
        int next_report = 10;
        std::cout << (distinct ? "distinct" : "multiplicity") << '\n';
        std::cout << "term 1 1\n";
        for (int n = 2; n <= limit; ++n) {
            int p = factor[n], q = n / p;
            bool marked = count[index[p]] <= 1;
            count[n] = count[q] + (marked && (!distinct || q % p != 0));
            if (count[n] <= 1) {
                ++accepted;
                if (accepted <= 70) std::cout << "term " << accepted << ' ' << n << '\n';
            }
            if (n == next_report) {
                std::cout << "count " << n << ' ' << accepted << '\n';
                next_report *= 10;
            }
        }
    }
}
