// Exact consecutive verification of Hanna's two possible first nonintegral terms.
// Build: c++ -O3 -std=c++17 -fopenmp verify.cpp -o verify
// Run: OMP_NUM_THREADS=4 ./verify 8 100000
#include <algorithm>
#include <charconv>
#include <cstdint>
#include <iostream>
#include <string_view>
#include <vector>

using U = std::uint64_t;
using Cell = std::uint32_t;
constexpr unsigned maximum_order = 1000000;

unsigned read_order(std::string_view token) {
    unsigned k = 0;
    const auto res = std::from_chars(token.data(), token.data()+token.size(), k);
    if (res.ec != std::errc{} || res.ptr != token.data()+token.size() ||
        k < 8 || k > maximum_order) return 0;
    return k;
}

// c[t] = a[k+t]-1, reduced modulo q. The loop supplies all values before use.
std::vector<Cell> first_block(unsigned k, unsigned q) {
    const unsigned m = k/2, e = k%2, ell = m+e;
    const U A = m-1;
    std::vector<Cell> c(k);
    U prefix = A % q, conv = 0, correction = (A << e) % q;
    for (unsigned t=0; t<ell; ++t) {
        c[t] = prefix;
        prefix = 2*prefix;
        if (prefix >= q) prefix -= q;
    }
    for (unsigned s=0; s<m; ++s) {
        const unsigned t=ell+s, v=2*s+e;
        if (s == 0) conv = c[v];
        else conv = (4*conv + c[v] + 2*U(c[v-1]) + q-correction) % q;
        correction = (4*correction) % q;
        c[t] = (prefix + A*conv + (e==0 ? c[s] : 0)) % q;
        prefix += c[t];
        if (prefix >= q) prefix -= q;
    }
    return c;
}

// The numerator at 2k+r for r=0,1, omitting division. For r=1,
// a[2k] is entered as 'next' in the same residue ring.
unsigned numerator(const std::vector<Cell>& c, unsigned k, unsigned r,
                   unsigned q, unsigned next=0) {
    const unsigned m=k/2;
    U sum=0;
    for (unsigned j=1; j<=m; ++j) {
        const U left = (j==1 && r==1) ? next : 1+c[k+r-j];
        sum += left * (1+c[r+j]);
    }
    return sum%q;
}

struct Result { unsigned first, second; };
Result residues(unsigned k) {
    const unsigned m=k/2;
    auto c=first_block(k,m);
    const unsigned first = numerator(c,k,0,m);
    if (first != 0) return {first,0};
    const unsigned q=2*m-1;
    c=first_block(k,q);
    const unsigned next=2*numerator(c,k,0,q)%q; // 2*m=1 mod q
    return {0,numerator(c,k,1,q,next)};
}

int main(int argc, char** argv) {
    const bool full=argc==4 && std::string_view(argv[3])=="--all-residues";
    const unsigned lo=(argc==3 || full) ? read_order(argv[1]) : 0;
    const unsigned hi=(argc==3 || full) ? read_order(argv[2]) : 0;
    if (lo==0 || hi<lo) {
        std::cerr << "Usage: verify first last [--all-residues] (8 <= first <= last <= 1000000)\n";
        return 2;
    }
    std::vector<Result> out(hi-lo+1);
    #pragma omp parallel for schedule(dynamic,16)
    for (int i=0; i<int(out.size()); ++i) out[i]=residues(lo+i);
    unsigned early=0, late=0, survivors=0;
    for (unsigned i=0; i<out.size(); ++i) {
        const auto [r,s]=out[i];
        if (full) std::cout<<"residues "<<lo+i<<" "<<r<<" "<<s<<"\n";
        if (r) ++early;
        else if (s) { ++late; std::cout<<"delayed "<<lo+i<<" "<<s<<"\n"; }
        else { ++survivors; std::cout<<"survivor "<<lo+i<<"\n"; }
    }
    std::cout<<"range "<<lo<<" "<<hi<<" early "<<early<<" delayed "<<late
             <<" survivors "<<survivors<<"\n";
    return survivors!=0;
}
