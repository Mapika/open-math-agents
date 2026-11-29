// Reconstruct the first 100 million terms of OEIS A356850 from its definition.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <vector>

struct CandidateList {
    int window;
    unsigned signature;
    int first;
};

int main() {
    constexpr int count = 100'000'000;
    constexpr int limit = 2 * count;
    constexpr int history = 32;
    constexpr std::array small_primes = {2, 3, 5, 7, 11, 13, 17};
    constexpr int signatures = 1 << small_primes.size();
    static_assert(static_cast<int64_t>(1) << history > limit);

    // Each distinct prime power dividing m contributes one to Omega(m).
    std::vector<uint8_t> window(limit + 1);
    for (int prime = 2; prime <= limit; ++prime) {
        if (window[prime] != 0) continue;
        for (int64_t power = prime; power <= limit; power *= prime) {
            for (int64_t multiple = power; multiple <= limit; multiple += power) {
                ++window[multiple];
            }
        }
    }

    std::vector<uint8_t> signature(limit + 1);
    for (unsigned bit = 0; bit < small_primes.size(); ++bit) {
        for (int m = small_primes[bit]; m <= limit; m += small_primes[bit]) {
            signature[m] |= 1u << bit;
        }
    }

    // Candidates in each list are in ascending order. Remove a candidate
    // only when it is selected. The seeds 1 and 2 are already used.
    std::vector<CandidateList> lists;
    std::array<std::array<int, signatures>, history> list_ids{};
    std::vector<int> next(limit + 1);
    for (int m = limit; m >= 3; --m) {
        auto &id = list_ids[window[m]][signature[m]];
        if (id == 0) {
            lists.push_back({window[m], signature[m], 0});
            id = static_cast<int>(lists.size());
        }
        auto &list = lists[id - 1];
        next[m] = list.first;
        list.first = m;
    }

    std::array<int, history> recent{1, 2};
    std::array<unsigned, history> forbidden{};
    int maximum = 2, last = 2, current_odd_run = 0, longest_odd_run = 1;
    int index_of_32 = 0, index_of_48 = 0;
    std::vector<int> fixed_points{1, 2};
    uint64_t digest = 0;
    for (int index = 3; index <= count; ++index) {
        for (int width = 1; width < history; ++width) {
            int position = index - 1 - width;
            forbidden[width] = forbidden[width - 1];
            if (position >= 0) forbidden[width] |= signature[recent[position % history]];
        }

        int best = limit + 1, previous_in_list = 0;
        CandidateList *winning_list = nullptr;
        for (auto &list : lists) {
            if (!list.first || list.first >= best) continue;
            if ((list.signature & forbidden[list.window]) != 0) continue;
            int previous = 0;
            for (int m = list.first; m && m < best; previous = m, m = next[m]) {
                bool admissible = true;
                for (int distance = 1; distance <= list.window && distance < index; ++distance) {
                    int earlier = recent[(index - 1 - distance) % history];
                    if (std::gcd(m, earlier) != 1) {
                        admissible = false;
                        break;
                    }
                }
                if (admissible) {
                    best = m;
                    previous_in_list = previous;
                    winning_list = &list;
                    break;
                }
            }
        }
        if (!winning_list) {
            std::cerr << "Increase candidate limit at index " << index << '\n';
            return 1;
        }
        if (previous_in_list) next[previous_in_list] = next[best];
        else winning_list->first = next[best];

        recent[(index - 1) % history] = best;
        last = best;
        maximum = std::max(maximum, best);
        if (index == best) fixed_points.push_back(index);
        if (best == 32) index_of_32 = index;
        if (best == 48) index_of_48 = index;
        current_odd_run = best % 2 ? current_odd_run + 1 : 0;
        longest_odd_run = std::max(longest_odd_run, current_odd_run);
        digest = digest * 1'000'003 + static_cast<unsigned>(best);
    }
    std::cout << "terms " << count << "\nmaximum " << maximum << "\nlast " << last
              << "\nlongest odd run " << longest_odd_run << "\nindex of 32 " << index_of_32
              << "\nindex of 48 " << index_of_48 << "\nfixed points";
    for (int i : fixed_points) std::cout << ' ' << i;
    std::cout << "\ndigest " << std::hex << digest << '\n';
}
