// Count width-two presentations with negative linear order coefficient.
// Compile with GCC or Clang in C++17 mode. Pass an inclusive size interval.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <numeric>

constexpr int maximum_size = 43;
using Count = std::uint64_t;
using SignedSum = __int128_t;
using Row = std::array<Count, maximum_size + 1>;
Row binomial[maximum_size + 1];

struct Enumeration {
    int a, b;
    std::array<SignedSum, maximum_size + 1> weights{};
    Count tested = 0;
    Count negative = 0;

    Enumeration(int first_length, int second_length) : a(first_length), b(second_length) {
        const Row &denominators = binomial[a + b - 1];
        Count multiple = 1;
        for (int k = 0; k <= a; ++k)
            multiple = std::lcm(multiple, denominators[k]);
        for (int k = 0; k <= a; ++k) {
            SignedSum magnitude = multiple / denominators[k];
            weights[k] = k % 2 ? -magnitude : magnitude;
        }
    }

    // A_r < B_s is the first relation. Positive p means A_p < B_q,
    // negative p means B_q < A_{-p}, and a zero row means no relation.
    void test(int r, int s, int p, int q) {
        std::array<Row, maximum_size + 1> counts{};
        for (int j = 0; j <= b; ++j)
            counts[j][0] = 1;
        for (int i = 1; i <= a; ++i) {
            int first = 1, last = b;
            if (i <= r) last = std::min(last, s - 1);
            if (p > 0 && i <= p) last = std::min(last, q - 1);
            if (p < 0 && i >= -p) first = q + 1;

            Row added{}, previous{};
            previous[0] = 1;
            for (int j = 1; j <= b; ++j) {
                Row old = counts[j];
                int degree = std::min(i, j);
                if (first <= j && j <= last)
                    for (int k = 1; k <= degree; ++k)
                        added[k] += previous[k - 1];
                for (int k = 1; k <= degree; ++k)
                    counts[j][k] += added[k];
                previous = old;
            }
        }
        SignedSum linear = 0;
        for (int k = 0; k <= a; ++k)
            linear += weights[k] * counts[b][k];
        ++tested;
        if (linear < 0) ++negative;
    }

    void run() {
        test(0, 1, 0, 1);
        for (int r = 1; r <= a; ++r) {
            for (int s = 1; s <= b; ++s) {
                test(r, s, 0, 1);
                for (int p = r + 1; p <= a; ++p)
                    for (int q = s + 1; q <= b; ++q)
                        test(r, s, p, q);
                for (int p = 1; p <= a; ++p)
                    for (int q = 1; q <= b; ++q)
                        if (r < p || q < s) test(r, s, -p, q);
            }
        }
    }
};

int main(int argc, char **argv) {
    if (argc != 3) return 1;
    int first = std::atoi(argv[1]), last = std::atoi(argv[2]);
    if (first < 2 || first > last || last > maximum_size) return 1;
    for (int i = 0; i <= maximum_size; ++i) {
        binomial[i][0] = binomial[i][i] = 1;
        for (int j = 1; j < i; ++j)
            binomial[i][j] = binomial[i - 1][j - 1] + binomial[i - 1][j];
    }
    for (int n = first; n <= last; ++n) {
        Count tested = 0, negative = 0;
        for (int a = 1; a <= n / 2; ++a) {
            Enumeration cases(a, n - a);
            cases.run();
            tested += cases.tested;
            negative += cases.negative;
        }
        std::cout << n << ' ' << tested << ' ' << negative << std::endl;
    }
}
