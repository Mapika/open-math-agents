#include <cstdint>
#include <iostream>
#include <vector>

int main() {
    constexpr std::uint64_t limit = 1000000000;
    std::vector<bool> orbit(limit + 1);
    orbit[1] = true;
    for (std::uint64_t n=1; n <= (limit-1)/2; ++n) {
        if (!orbit[n]) continue;
        orbit[2*n+1] = true;
        if (n <= (limit-1)/3) orbit[3*n+1] = true;
    }
    std::uint64_t terms=0, pairs=0, base=0, report=10;
    for (std::uint64_t n=1; n<=limit; ++n) {
        if (orbit[n]) {
            ++terms;
            if (orbit[n-1]) {
                ++pairs;
                if (n%6!=4) return 1;
                if (orbit[(n-4)/6]) ++base;
            }
        }
        if (n==report) {
            std::cout << n << " " << terms << " " << pairs << " " << base << std::endl;
            report *= 10;
        }
    }
}
