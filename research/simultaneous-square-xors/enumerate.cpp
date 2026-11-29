// g++ -O3 -std=c++17 enumerate.cpp -o enumerate && ./enumerate
// Optional arguments are the half-open bounds on the root index j.
#include <cinttypes>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <limits>
#include <set>
#include <tuple>

using U = std::uint64_t;
using Wide = __uint128_t;
constexpr U stop = U{1} << 32;
constexpr U max_u = std::numeric_limits<U>::max();

U floor_sqrt(Wide m) {
    // Floating point proposes an index. Exact products determine the result.
    const long double estimate = std::sqrt(static_cast<long double>(m));
    U r = estimate >= std::ldexp(1.0L, 64) ? max_u : static_cast<U>(estimate);
    while (Wide(r) * r > m) --r;
    while (r < max_u && Wide(r + 1) * (r + 1) <= m) ++r;
    return r;
}

int main(int argc, char** argv) {
    const U first = argc > 1 ? std::strtoull(argv[1], nullptr, 10) : 0;
    const U end = argc > 2 ? std::strtoull(argv[2], nullptr, 10) : stop;
    if (end > stop || first > end) return 1;
    std::set<std::tuple<U,U,U>> exceptions;
    for (U j = first; j < end; ++j) {
        const U target = j*(j + 1);
        U x = target;
        for (;;) {
            // Only the low 64 bits of x^2 can intersect target.
            const U next = target - 2*((x*x) & target);
            if (next == x) break;
            x = next;
        }
        const U mask = (x*x) & target;
        const U remainder = target - mask;
        const bool forward = remainder >= mask;
        const U absolute = forward ? remainder-mask : mask-remainder;
        if (absolute == 0 || absolute > max_u/2) continue;
        const U k = 2*absolute;
        const Wide square = Wide(k)*k;
        const Wide difference = Wide(2)*k;
        const Wide plus = square ^ (square + difference + 1);
        const Wide minus = square ^ (square - difference + 1);
        const U root = 2*j + 1;
        if ((forward ? plus : minus) != Wide(root)*root) return 2;
        const Wide other = forward ? minus : plus;
        const U companion = floor_sqrt(other);
        if (Wide(companion)*companion != other) continue;
        const U t = k & (U{0}-k);
        if (t >= 2 && Wide(t)*(t-2) == Wide(2)*k) continue;
        exceptions.emplace(k, forward ? root : companion, forward ? companion : root);
    }
    for (const auto& [k, plus, minus] : exceptions)
        std::printf("%" PRIu64 " %" PRIu64 " %" PRIu64 "\n", k, plus, minus);
}
