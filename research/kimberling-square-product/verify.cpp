#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <vector>

using U = std::uint64_t;

struct Filter {
    unsigned p;
    std::vector<bool> residue;
    std::vector<U> keep;
};

static bool prime(unsigned p) {
    for (unsigned d=2; d*d<=p; ++d)
        if (p%d==0) return false;
    return p>=2;
}

// Counts only until two representations have been found. Direct enumeration
// tries each positive x<y with n-y*y>x*x, fixing z=(n-x*x)/y.
static unsigned exact(U n) {
    unsigned count=0;
    for (U y=2; y*y<n; ++y) {
        for (U x=1; x<y && x*x<n-y*y; ++x) {
            if ((n-x*x)%y==0 && ++count==2) return 2;
        }
    }
    return count;
}

int main(int argc,char**argv) {
    const U stop=argc==2 ? std::strtoull(argv[1],nullptr,10) : U(1)<<40;
    // Keep dimensions small enough that squaring every y is exact in U.
    if (stop<20000 || stop>(U(1)<<48)) return 2;
    constexpr U split=20000;
    unsigned last_zero=0, last_one=0;
    for (unsigned n=0;n<split;++n) {
        auto v=exact(n);
        if (v==0) last_zero=n;
        if (v==1) last_one=n;
    }
    if(last_zero!=1722||last_one!=1482) return 3;

    // For n>=20000 and p<=97 both roots 0<x<p give z>p.
    std::vector<Filter> filters;
    for (unsigned p=3;p<=97;p+=2) if (prime(p)) {
        Filter f{p,std::vector<bool>(p),{}};
        for (unsigned x=1;x<p;++x) f.residue[x*x%p]=true;
        filters.push_back(f);
    }

    U period=1;
    std::vector<unsigned> classes={0};
    unsigned first=0;
    while(first<filters.size() && filters[first].p<=19) {
        auto& f=filters[first++];
        std::vector<unsigned> next;
        for (unsigned c:classes) for (unsigned i=0;i<f.p;++i) {
            U n=c+period*i;
            if (!f.residue[n%f.p]) next.push_back(n);
        }
        period*=f.p;
        classes.swap(next);
    }
    for (unsigned i=first;i<filters.size();++i) {
        auto& f=filters[i];
        for (unsigned r=0;r<f.p;++r) {
            U mask=0;
            for (unsigned j=0;j<64;++j)
                if (!f.residue[(r+period*j)%f.p]) mask|=U(1)<<j;
            f.keep.push_back(mask);
        }
    }

    // Surviving the moduli up to 97 is possible. Use further primes only
    // when 2*p*p<=n; small exact survivors are tested by definition.
    std::vector<Filter> more;
    for (unsigned p=101;p<1100;p+=2) if (prime(p)) {
        Filter f{p,std::vector<bool>(p),{}};
        for (unsigned x=1;x<p;++x) f.residue[x*x%p]=true;
        more.push_back(f);
    }
    U tested=0,max_tested=0,exceptions=0;
    const U jump=64*period;
    for (unsigned c:classes) {
        for (U start=c;start<=stop;start+=jump) {
            U mask=~U(0);
            for (unsigned i=first;mask && i<filters.size();++i) {
                const auto& f=filters[i];
                mask&=f.keep[start%f.p];
            }
            while(mask) {
                unsigned j=std::countr_zero(mask);
                mask &= mask-1;
                U n=start+period*j;
                if(n<split || n>stop) continue;
                bool rescued=false;
                for (const auto& f:more) {
                    if(2*U(f.p)*f.p>n) break;
                    if(f.residue[n%f.p]) { rescued=true;break; }
                }
                if(!rescued) {
                    ++tested;
                    max_tested=std::max(max_tested,n);
                    if(exact(n)<2) {++exceptions;std::cout<<"unexpected "<<n<<'\n';}
                }
            }
        }
    }
    std::cout<<"endpoint "<<stop<<" wheel "<<period<<" classes "<<classes.size()
        <<" last_zero "<<last_zero<<" last_one "<<last_one
        <<" direct_survivors "<<tested<<" largest "<<max_tested
        <<" unexpected "<<exceptions<<'\n';
    return exceptions!=0;
}
