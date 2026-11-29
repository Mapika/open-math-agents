// Enumerate the record positions below 10^10000 for OEIS A309393.
#include <algorithm>
#include <iostream>
#include <string>
#include <vector>

constexpr int digits = 10000;
constexpr int suffix_digits = 5;
constexpr int width = 100000;

int digit_sum(int number) {
    int sum = 0;
    while (number > 0) {
        sum += number % 10;
        number /= 10;
    }
    return sum;
}

int transform(int number) {
    int total = number;
    while (number >= 10) {
        number = digit_sum(number);
        total += number;
    }
    return total;
}

int main() {
    std::vector<int> suffix_sum(width), tails(9 * digits + 1);
    for (int u = 0; u < width; ++u) suffix_sum[u] = digit_sum(u);
    for (int s = 0; s <= 9 * digits; ++s) tails[s] = transform(s);
    int largest_offset = *std::max_element(tails.begin(), tails.end());
    if (largest_offset + 10 >= width) return 1;

    // Outputs whose quotient by width is zero use the literal transformation.
    std::vector<int> initial(width);
    for (int x = 1; x < width; ++x) {
        int y = transform(x);
        if (y < width) ++initial[y];
    }
    int record = 0;
    for (int y = 1; y < width; ++y) {
        if (initial[y] > record) {
            record = initial[y];
            std::cout << record << ' ' << y << '\n';
        }
    }

    std::vector<int> current(width), previous(width);
    auto same_block = [&](int prefix_sum) {
        std::fill(current.begin(), current.end(), 0);
        for (int u = 0; u < width; ++u) {
            int r = u + tails[prefix_sum + suffix_sum[u]];
            if (r < width) ++current[r];
        }
    };

    std::vector<std::vector<int>> envelope(10, std::vector<int>(width));
    for (int d = 1; d <= digits - suffix_digits; ++d) {
        for (int a = 1; a <= 9; ++a) {
            int largest_sum = a + 9 * (d - 1);
            same_block(largest_sum);
            for (int r = 0; r < width; ++r) {
                envelope[a][r] = std::max(envelope[a][r], current[r]);
            }
            std::fill(previous.begin(), previous.end(), 0);
            for (int u = 0; u < width; ++u) {
                int r = u + tails[largest_sum - 1 + suffix_sum[u]] - width;
                if (r >= 0) ++previous[r];
            }
            bool possible_record = false;
            for (int r = 0; r < width; ++r) {
                if (envelope[a][r] + previous[r] > record) {
                    possible_record = true;
                    break;
                }
            }
            if (!possible_record) continue;

            // The representatives are in numerical order as length increases.
            for (int length = 1; length <= d; ++length) {
                same_block(a + 9 * (length - 1));
                for (int r = 0; r < width; ++r) {
                    int count = current[r] + previous[r];
                    if (count <= record) continue;
                    record = count;
                    std::string suffix = std::to_string(width + r).substr(1);
                    std::cout << record << ' ' << a << std::string(length - 1, '9')
                              << std::string(d - length, '0') << suffix << '\n';
                }
            }
        }
    }
    std::cerr << "Maximum offset " << largest_offset << '\n';
}
