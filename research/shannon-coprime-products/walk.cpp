#include <algorithm>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <numeric>
#include <sstream>
#include <string>
#include <unordered_set>
#include <vector>
using value_t = std::uint64_t;

int main(int argc, char** argv) {
    if (argc != 2) return 1;
    std::ifstream reference(argv[1]);
    std::vector<value_t> prefix;
    unsigned index;
    value_t value;
    std::string line;
    while (std::getline(reference, line)) {
        if (line.empty() || line[0] == '#') continue;
        std::istringstream record(line);
        if (!(record >> index >> value)) return 2;
        if (index != prefix.size() + 1) return 2;
        prefix.push_back(value);
    }
    if (prefix.size() < 80) return 3;
    constexpr unsigned limit = 10000000;
    constexpr value_t small = 1u << 27;
    std::vector<bool> used(small), seen(limit + 1);
    std::unordered_set<value_t> large_products;
    std::vector<unsigned> next(2, 1);
    unsigned current = 1, missing = 1;
    for (unsigned n = 1; n <= limit; ++n) {
        if (n <= prefix.size() && current != prefix[n-1]) return 4;
        if (current <= limit && !seen[current]) {
            seen[current] = true;
            if (current == 2054) std::cout << "first 2054: " << n << '\n';
            while (missing <= limit && seen[missing]) ++missing;
        }
        if (n == 1000000 || n == limit)
            std::cout << n << " terms: smallest missing " << missing << '\n';
        if (n == limit) break;
        if (current >= next.size()) next.resize(current * 2ull + 1, 1);
        unsigned& candidate = next[current];
        for (;; ++candidate) {
            const value_t product = value_t(current) * candidate;
            if (product < small ? used[product] : large_products.count(product)) continue;
            if (std::gcd(current, candidate) != 1) continue;
            if (product < small) used[product] = true; else large_products.insert(product);
            current = candidate++;
            break;
        }
    }
}
