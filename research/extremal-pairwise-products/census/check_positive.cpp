// Verify groups of seven-entry prefixes extended by every legal eighth entry.
// Input is the decompressed certificate on standard input.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <set>
#include <stdexcept>
#include <string>
#include <unordered_set>
#include <utility>

unsigned read_word() {
    int a = std::cin.get(), b = std::cin.get();
    if (a < 0 || b < 0) throw std::runtime_error("incomplete certificate");
    return unsigned(a + 256*b);
}

int main(int argc, char** argv) {
    if (argc != 2) throw std::runtime_error("expected integer maximum");
    const int top = std::stoi(argv[1]);
    if (top < 8 || top > 1000) throw std::runtime_error("unsupported maximum");
    const int groups = 107498;
    std::ios::sync_with_stdio(false);
    using Order = std::array<unsigned char, 28>;
    std::set<Order> seen;
    unsigned total = 0, rows = 0;
    for (int group = 0; group < groups; ++group) {
        const int length = read_word();
        if (!length) throw std::runtime_error("empty group");
        Order signature{};
        std::unordered_set<uint64_t> ext;
        for (int row = 0; row < length; ++row) {
            std::array<int, 7> x;
            x[0] = top;
            for (int i = 1; i < 7; ++i) {
                x[i] = read_word();
                if (x[i] <= 0 || x[i] >= x[i-1]) throw std::runtime_error("bad marks");
            }
            std::array<std::pair<int, unsigned char>, 28> old;
            int n = 0;
            for (int i = 0; i < 7; ++i)
                for (int j = i; j < 7; ++j) {
                    old[n] = {x[i]*x[j], n};
                    ++n;
                }
            std::sort(old.begin(), old.end());
            Order current;
            for (int j = 0; j < 28; ++j) {
                if (j && old[j-1].first == old[j].first) throw std::runtime_error("tied prefix");
                current[j] = old[j].second;
            }
            if (!row) {
                signature = current;
                if (!seen.insert(signature).second) throw std::runtime_error("duplicate group");
            } else if (current != signature) throw std::runtime_error("mixed group");

            // pos[i] counts the old products strictly below x[i]*z.
            std::array<int, 7> pos{};
            for (int z = 1; z < x[6]; ++z) {
                bool strict = true;
                uint64_t insertions = 0;
                for (int i = 0; i < 7; ++i) {
                    int product = x[i]*z;
                    while (pos[i] < 28 && old[pos[i]].first < product) ++pos[i];
                    if (pos[i] < 28 && old[pos[i]].first == product) strict = false;
                    insertions = (insertions << 5) | unsigned(pos[i]);
                }
                if (strict) ext.insert(insertions);
            }
        }
        total += ext.size();
        rows += length;
    }
    if (std::cin.get() != EOF) throw std::runtime_error("trailing data");
    std::cout << top << ": " << rows << " prefixes, " << total << " distinct strict orders\n";
}
