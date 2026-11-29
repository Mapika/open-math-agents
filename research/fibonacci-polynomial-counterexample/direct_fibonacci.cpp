// Directly sum the original recurrence over every residue of each prime factor.
// Build with c++ -std=c++20 -O3 -fopenmp direct_fibonacci.cpp -o verify.
#include <bit>
#include <cinttypes>
#include <cstdint>
#include <cstdio>

constexpr std::uint64_t n = 12551851215845453ULL;
static_assert(n == 19739ULL * 20051ULL * 31713677ULL);

template<std::uint64_t p>
std::uint64_t fibonacci(std::uint64_t x) {
    // (a,b) = (F_k(x), F_{k+1}(x)). Doubling follows by squaring
    // the matrix [[x,1],[1,0]]^k, then optionally appending one step.
    std::uint64_t a=0, b=1;
    for (int bit=std::bit_width(n)-1; bit>=0; --bit) {
        const auto even = a*((2*b+p-(x*a)%p)%p)%p;
        const auto odd = (b*b+a*a)%p;
        if ((n>>bit)&1) {
            a=odd;
            b=(x*odd+even)%p;
        } else {
            a=even;
            b=odd;
        }
    }
    return a;
}

template<std::uint64_t p>
bool verify() {
    for (std::uint64_t d=2; d*d<=p; ++d)
        if (p%d==0) return false;
    std::uint64_t sum=0;
    #pragma omp parallel for reduction(+:sum) schedule(static)
    for (std::int64_t x=0; x<static_cast<std::int64_t>(p); ++x)
        sum+=fibonacci<p>(x);
    const std::uint64_t residue=((n/p)%p)*(sum%p)%p;
    std::printf("p=%" PRIu64 " field sum=%" PRIu64 " full interval=%" PRIu64 "\n",p,sum%p,residue);
    return residue+1==p;
}

int main() {
    return verify<19739>() && verify<20051>() && verify<31713677>() ? 0 : 1;
}
