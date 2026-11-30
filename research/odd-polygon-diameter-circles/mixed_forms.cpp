// Exact first-digit necessary conditions for rational Laurent sums.
#include <algorithm>
#include <cassert>

struct Bin {
    int count = 0;
    int positive = 0;
    int negative = 0;
    int greatest_positive = 0;
    int greatest_negative = 0;

    void add(int c) {
        ++count;
        if (c > 0) {
            positive += c;
            greatest_positive = std::max(greatest_positive, c);
        } else {
            negative -= c;
            greatest_negative = std::max(greatest_negative, -c);
        }
    }

    int total() const { return positive - negative; }

    bool can_vanish(int pure_prime) const {
        if (count == 0) return true;
        if (pure_prime && total() % pure_prime != 0) return false;
        if (!pure_prime && count < 5 && total() % 3 != 0) return false;
        if (count <= 2 && total() != 0) return false;
        const int k = pure_prime ? pure_prime : 3;
        return k * greatest_positive <= positive + (k - 1) * negative &&
               k * greatest_negative <= negative + (k - 1) * positive;
    }
};

// Each row of words, forced or comparisons has rank entries. The caller checks
// coefficient mass < 10^6 per sum. Dot products use 64 bits for at most five
// signed 32-bit coordinates multiplied by single base-3 or base-5 digits.
extern "C" void screen(int p, int other, int rank, int count, const int* offsets,
                       const int* words, const int* coeff, const int* forced,
                       int forced_count, const int* comparisons, int comparison_count,
                       int* result) {
    assert(1 <= rank && rank <= 5 && (p == 3 || p == 5));
    assert(other == 0 || other == 3 || other == 5);
    int limit = 1;
    for (int i = 0; i < rank; ++i) limit *= p;
    for (int code = 1; code < limit; ++code) {
        int digits[5] = {}, last = 0, rest = code;
        for (int i = 0; i < rank; ++i) {
            digits[i] = rest % p;
            if (digits[i]) last = digits[i];
            rest /= p;
        }
        if (last != 1) continue;
        auto value = [&](const int* v) {
            long long sum = 0;
            for (int i = 0; i < rank; ++i)
                sum += static_cast<long long>(v[i]) * digits[i];
            return static_cast<int>((sum % p + p) % p);
        };
        bool conflicts = false;
        for (int i = 0; i < forced_count; ++i)
            if (value(forced + rank * i)) { conflicts = true; break; }
        if (conflicts) continue;

        bool exact = true, higher = true;
        if (!other)
            for (int i = 0; i < comparison_count; ++i)
                if (!value(comparisons + rank * i)) { exact = false; break; }
        for (int j = 0; j < count && (exact || higher); ++j) {
            Bin bins[5];
            for (int i = offsets[j]; i < offsets[j+1]; ++i)
                bins[value(words + rank * i)].add(coeff[i]);
            for (int i = 0; i < p; ++i) {
                const int difference = bins[i].total() - bins[0].total();
                if (other ? difference % other != 0 : difference != 0) exact = false;
                if (!bins[i].can_vanish(other ? 0 : p)) higher = false;
            }
        }
        result[code] = int(exact) + 2 * int(higher);
    }
}
