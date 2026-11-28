// Integer verifier for the eight parameter values in kuca_three_even.md.
// Compile with c++ -std=c++17 -O3 kuca_three_even.cpp and run.
#include <array>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <vector>

using Index = std::size_t;
using Word = std::uint64_t;

bool bit(const std::vector<Word>& words, Index i) {
    return (words[i / 64] >> (i % 64)) & 1;
}

std::vector<Word> odd_terms(Index n, Index length) {
    const Index longest = n * n + 1;
    std::vector<Word> words((length + 63) / 64);
    words[0] = 1;
    for (Index i = 1; i < length; ++i) {
        const unsigned predecessors = bit(words, i - 1)
            + (i >= n && bit(words, i - n))
            + (i >= longest && bit(words, i - longest));
        if (predecessors == 1)
            words[i / 64] |= Word{1} << (i % 64);
    }
    return words;
}

bool successful_window(const std::vector<Word>& terms, Index n, Index start) {
    const Index longest = n * n + 1;
    const Index width = 10 * longest;
    const std::array<Index, 4> offsets{0, 1, n, longest};
    std::vector<unsigned char> marked(width);
    std::vector<unsigned char> counts(width - longest);
    std::vector<Index> queue;
    for (Index i = 0; i < width; ++i)
        marked[i] = bit(terms, start + i);
    for (Index base = 0; base < counts.size(); ++base) {
        for (Index offset : offsets)
            counts[base] += marked[base + offset];
        if (counts[base] == 3)
            queue.push_back(base);
    }
    for (Index next = 0; next < queue.size(); ++next) {
        const Index base = queue[next];
        for (Index offset : offsets) {
            const Index i = base + offset;
            if (marked[i])
                continue;
            marked[i] = true;
            for (Index distance : offsets) {
                if (i >= distance && i - distance < counts.size()
                    && ++counts[i - distance] == 3)
                    queue.push_back(i - distance);
            }
        }
    }
    Index run = 0;
    for (bool position : marked) {
        run = position ? run + 1 : 0;
        if (run == longest)
            return true;
    }
    return false;
}

// Search all odd pairs i <= j. In each bit position s, once and twice
// record whether one or two different pairs with i+j=s have been seen.
bool finite_range(const std::vector<Word>& terms, Index n, Index length) {
    const Index longest = n * n + 1;
    const Index words = terms.size();
    std::vector<Word> once(words), twice(words);
    for (Index s = 0; s <= longest - n; ++s)
        twice[s / 64] |= Word{1} << (s % 64); // preceding Kuca theorem
    if (length % 64)
        twice.back() |= ~Word{0} << (length % 64);
    const std::array<Index, 3> even{2, 2 * n, 2 * longest};
    for (Index i = 0; i < even.size(); ++i) {
        for (Index j = i; j < even.size(); ++j) {
            const Index half = (even[i] + even[j]) / 2;
            if (half < n || half - n >= length)
                continue;
            const Index s = half - n;
            const Word flag = Word{1} << (s % 64);
            twice[s / 64] |= once[s / 64] & flag;
            once[s / 64] |= flag;
        }
    }

    std::vector<Index> pending;
    for (Index h = 0; h < words; ++h)
        if (twice[h] != ~Word{0})
            pending.push_back(h);
    for (Index i = 0; 2 * i < length && !pending.empty(); ++i) {
        if (!bit(terms, i))
            continue;
        Index remaining = 0;
        for (Index h : pending) {
            const Index start = 64 * h;
            if (start + 64 > 2 * i) {
                Word candidates = 0;
                if (start < i) {
                    candidates = terms.front() << (i - start);
                } else {
                    const Index base = (start - i) / 64;
                    const Index offset = (start - i) % 64;
                    candidates = terms[base] >> offset;
                    if (offset && base + 1 < words)
                        candidates |= terms[base + 1] << (64 - offset);
                }
                if (start < 2 * i)
                    candidates &= ~Word{0} << (2 * i - start);
                twice[h] |= once[h] & candidates;
                once[h] |= candidates;
            }
            if (twice[h] != ~Word{0})
                pending[remaining++] = h;
        }
        pending.resize(remaining);
    }
    return pending.empty();
}

int main() {
    for (Index n : {5, 9, 17, 33, 65, 129, 257, 513}) {
        const Index longest = n * n + 1;
        const Index d = longest - n;
        const Index start = n * d + (n == 513 ? 10 * longest : 0);
        const Index end = start + 20 * longest;
        const Index length = 2 * end + 1;
        auto terms = odd_terms(n, length);
        if (!successful_window(terms, n, start)
            || !successful_window(terms, n, start + 10 * longest)
            || !finite_range(terms, n, length))
            throw std::runtime_error("certificate failed");
        std::cout << "n=" << n << " finite through s=" << length - 1
                  << " and two disjoint tail certificates" << std::endl;
    }
}
