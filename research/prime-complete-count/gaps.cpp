// Exhaustive verification through 2^64 - 1. Requires GCC/Clang with unsigned __int128.
// g++ -O3 -std=c++17 -fopenmp gaps.cpp -o gaps && OMP_NUM_THREADS=4 ./gaps
// Twelve prime bases are deterministic in this range by Sorenson and Webster.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <limits>
#include <vector>
using U = std::uint64_t;
using Wide = unsigned __int128;
constexpr U limit = std::numeric_limits<U>::max();
constexpr std::array<U,17> primes{2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59};
std::vector<U> values;
void enumerate(U value, unsigned index) {
    values.push_back(value);
    if (index == primes.size()) return;
    const U p = primes[index];
    while (value <= limit / p) {
        value *= p;
        enumerate(value, index + 1);
    }
}
U power(U a, U e, U n) {
    U v = 1;
    while (e) {
        if (e & 1) v = Wide(v)*a % n;
        a = Wide(a)*a % n;
        e >>= 1;
    }
    return v;
}
bool prime(U n) {
    if (n < 2) return false;
    for (U p : primes) if (n % p == 0) return n == p;
    U d = n-1;
    unsigned k = 0;
    while (!(d & 1)) { d >>= 1; ++k; }
    for (unsigned j=0; j<12; ++j) {
        U a = power(primes[j], d, n);
        if (a==1 || a==n-1) continue;
        unsigned e=1;
        for (; e<k; ++e) {
            a = Wide(a)*a % n;
            if (a==n-1) break;
        }
        if (e==k) return false;
    }
    return true;
}
int main() {
    // 53# exceeds 2^64, so the list includes a sentinel prime beyond every possible support.
    enumerate(1,0);
    std::sort(values.begin(),values.end());
    if (std::adjacent_find(values.begin(),values.end()) != values.end()) return 2;
    std::vector<std::pair<U,U>> collisions;
    #pragma omp parallel
    {
        std::vector<std::pair<U,U>> local;
        #pragma omp for schedule(dynamic,512)
        for (std::size_t i=1;i<values.size()-1;++i) {
            U lo=values[i], hi=values[i+1], h=lo+1;
            while (h < hi && !prime(h)) h+=2;
            if (h >= hi) local.emplace_back(lo,hi);
        }
        #pragma omp critical
        collisions.insert(collisions.end(),local.begin(),local.end());
    }
    std::sort(collisions.begin(),collisions.end());
    std::printf("Prime-complete integers excluding 1: %zu\n",values.size()-1);
    for (auto [lo,hi] : collisions) {
        U p=lo-1, q=hi+1;
        while (!prime(p)) p-=2;
        while (!prime(q)) q+=2;
        std::printf("%llu < %llu < %llu < %llu\n",(unsigned long long)p,(unsigned long long)lo,
                     (unsigned long long)hi,(unsigned long long)q);
    }
}
