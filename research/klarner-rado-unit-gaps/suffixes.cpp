// C++17. Emit exact counts of the permitted 36-letter affine suffixes.
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <map>
#include <numeric>
#include <utility>
#include <vector>

using Word = std::uint64_t;
constexpr Word modulus = 8192ULL * 19683;  // 2^13 * 3^9.
constexpr Word period = 8 * modulus;
constexpr unsigned half_length = 18;
constexpr unsigned length = 2 * half_length;

class BitSet {
    std::vector<Word> words;
public:
    explicit BitSet(Word size) : words((size + 63) / 64) {}
    bool test(Word i) const { return ((words[i/64] >> (i%64)) & 1U) != 0; }
    void set(Word i) { words[i/64] |= Word{1} << (i%64); }
};

// Solve 27h+4 = v (mod M). Every solution class modulo M/27 has 27 lifts.
std::vector<Word> exceptional_parameters() {
    BitSet reached(modulus);
    std::vector<std::uint32_t> queue{1};
    std::vector<Word> parameters;
    reached.set(1);
    for (std::size_t i = 0; i < queue.size(); ++i) {
        Word r = queue[i];
        if (r%27 == 4) {
            parameters.push_back((r-4)/27);
        }
        for (Word m : {2, 3}) {
            Word next = (m*r+1) % modulus;
            if (!reached.test(next)) {
                reached.set(next);
                queue.push_back(static_cast<std::uint32_t>(next));
            }
        }
    }
    return parameters;
}

using Groups = std::map<Word, std::vector<Word>>;
void make_halves(unsigned depth, Word slope, Word intercept, Groups& groups) {
    if (depth == half_length) {
        groups[slope].push_back(intercept);
        return;
    }
    for (Word m : {2, 3})
        make_halves(depth+1, m*slope, m*intercept+1, groups);
}

using Histogram = std::vector<std::pair<Word, Word>>;
Histogram residues(const std::vector<Word>& values, Word multiplier, Word g) {
    std::vector<Word> reduced;
    reduced.reserve(values.size());
    for (Word v : values) reduced.push_back((multiplier*v) % g);
    std::sort(reduced.begin(), reduced.end());
    Histogram histogram;
    for (Word r : reduced) {
        if (histogram.empty() || histogram.back().first != r)
            histogram.emplace_back(r,1);
        else
            ++histogram.back().second;
    }
    return histogram;
}

int main() {
    const auto parameters = exceptional_parameters();
    std::map<Word, BitSet> masks;
    std::vector<Word> divisors;
    for (unsigned j = 0; j <= length; ++j) {
        Word slope = 1;
        for (unsigned k = 0; k < length; ++k) slope *= k < j ? 2 : 3;
        Word g = std::gcd(slope,period);
        divisors.push_back(g);
        if (masks.count(g)) continue;
        // All allowed residues r mod g satisfy r = 1 mod e.
        // Store floor(r/e), with e=gcd(g,8), to save space.
        Word e = std::gcd(g,Word{8});
        BitSet allowed(g/e);
        Word lifts = g / std::gcd(g,period/27);
        for (Word h : parameters)
            for (Word k = 0; k < lifts; ++k)
                allowed.set(((8*h+1+k*(period/27)) % g)/e);
        masks.emplace(g,std::move(allowed));
    }
    Groups halves;
    make_halves(0,1,0,halves);
    std::vector<Word> counts(length+1);
    for (const auto& [a, outer] : halves)
        for (const auto& [c, inner] : halves) {
            Word slope = a*c;
            unsigned j = 0;
            while (slope%2 == 0) { ++j; slope /= 2; }
            Word g = divisors[j], e = std::gcd(g,Word{8});
            auto outer_hist = residues(outer,1,g);
            auto inner_hist = residues(inner,a,g);
            const BitSet& allowed = masks.at(g);
            for (auto [b,n] : outer_hist)
                for (auto [d,m] : inner_hist) {
                    Word r = (b+d) % g;
                    if (r%e == 1%e && allowed.test(r/e)) counts[j] += n*m;
                }
        }
    for (Word n : counts) std::cout << n << '\n';
}
