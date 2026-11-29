#include <array>
#include <bit>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cassert>
#include <vector>
using Mask = uint32_t;

struct Order {
    std::array<Mask, 32> above{};
    bool insert(int lo, int hi, int n) {
        Mask low = Mask(1) << lo, high = Mask(1) << hi;
        if (above[hi] & low) return false;
        if (above[lo] & high) return true;
        Mask targets = high | above[hi];
        for (int x=0; x<n; ++x)
            if (x==lo || (above[x] & low)) above[x] |= targets;
        return true;
    }
};

struct Spectrum {
    int n, m;
    std::array<int,32> signs{};
    uint64_t count=0;
    explicit Spectrum(int size) : n(size),m(n-1) {}

    bool mixedWitnesses(const Order& order) {
        Mask smallest=0;
        int gap=0, orientation=0;
        for (int d=m;d>0;--d) if (!signs[d]) {
            Mask pos=0,neg=0;
            for (int i=0;i<n-d;++i) {
                if (order.above[i] & (Mask(1)<<(i+d))) pos |= Mask(1)<<i;
                if (order.above[i+d] & (Mask(1)<<i)) neg |= Mask(1)<<i;
            }
            for(int sign:{1,-1}) {
                if(sign>0 ? pos : neg) continue;
                Mask options=((Mask(1)<<(n-d))-1) & ~(sign>0 ? neg : pos);
                if (!options) return false;
                if (!smallest || std::popcount(options)<std::popcount(smallest)) {
                    smallest=options; gap=d; orientation=sign;
                }
            }
        }
        if (!smallest) return true;
        while (smallest) {
            int i=std::countr_zero(smallest);
            smallest &= smallest-1;
            Order next=order;
            if(next.insert(orientation>0 ? i : i+gap, orientation>0 ? i+gap : i, n)
               && mixedWitnesses(next)) return true;
        }
        return false;
    }
    void enumerate(const Order& order, int first, int d) {
        if (d==n) { count+=mixedWitnesses(order); return; }
        bool plusOnly=d==first || (d>first && signs[d-first]==1);
        for(int sign:{0,1,-1}) {
            if ((sign!=1 && plusOnly) || (d==m && sign==0) ||
                (sign<0 && d+first<=m)) continue;
            signs[d]=sign;
            if (!sign) { enumerate(order,first,d+1); continue; }
            Order next=order;
            bool ok=true;
            for(int i=0;i+d<n && ok;++i)
                ok=next.insert(sign>0 ? i : i+d,sign>0 ? i+d : i,n);
            if(ok) enumerate(next,first,d+1);
        }
    }
    uint64_t run() {
        if(n<=1)return 1;
        for(int a=1;a<=m;++a){
            signs.fill(0);
            enumerate(Order{},a,a);
        }
        return 2*count;
    }
};
int main(int argc,char**argv) {
    for(int j=1;j<argc;++j) {
        int n=std::atoi(argv[j]);
        assert(n>0 && n<=31);
        std::printf("%d %llu\n",n,(unsigned long long)Spectrum(n).run());
        std::fflush(stdout);
    }
}
