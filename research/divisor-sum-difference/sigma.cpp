#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <limits>
#include <vector>

// Enumerate sigma(k) multiplicatively on consecutive blocks, then scan the two cumulative counts.
int main(int argc, char** argv) {
    const uint32_t limit = argc == 2 ? std::strtoul(argv[1], nullptr, 10) : 300000000;
    if(limit<687 || limit>300000000) return 2;
    std::vector<uint16_t> frequency(limit+1,0);
    std::vector<uint32_t> primes;
    for(uint32_t p=2; uint64_t(p)*p<=limit; ++p){
        bool prime=true;
        for(uint32_t q:primes){
            if(uint64_t(q)*q>p) break;
            if(p%q==0){prime=false;break;}
        }
        if(prime) primes.push_back(p);
    }
    constexpr uint32_t width=1<<17;
    std::vector<uint32_t> residual(width);
    std::vector<uint64_t> sums(width);
    for(uint32_t lo=1;lo<=limit;lo+=width){
        uint32_t hi=std::min(limit,lo+width-1);
        for(uint32_t k=lo;k<=hi;++k){residual[k-lo]=k;sums[k-lo]=1;}
        for(uint32_t p:primes){
            if(uint64_t(p)*p>hi) break;
            for(uint32_t k=((lo+p-1)/p)*p;k<=hi;k+=p){
                auto& r=residual[k-lo];
                uint64_t geometric=1;
                do{r/=p;geometric=1+p*geometric;}while(r%p==0);
                sums[k-lo]*=geometric;
            }
        }
        for(uint32_t k=lo;k<=hi;++k){
            uint64_t s=sums[k-lo];
            if(residual[k-lo]>1) s*=1+uint64_t(residual[k-lo]);
            if(s<k) return 3;
            if(s<=limit){
                if(frequency[s]==std::numeric_limits<uint16_t>::max()) return 4;
                ++frequency[s];
            }
        }
    }
    int64_t inputs=0, images=0, top=-100;
    uint32_t last_nonnegative=0;
    std::vector<uint32_t> maxima;
    for(uint32_t n=1;n<=limit;++n){
        inputs+=frequency[n]; images+=(frequency[n]!=0);
        int64_t value=inputs+images-n;
        if(value>top){top=value;maxima.clear();}
        if(value==top) maxima.push_back(n);
        if(value>=0) last_nonnegative=n;
    }
    std::printf("Checked [1,%u], max %lld at",limit,(long long)top);
    for(auto n:maxima) std::printf(" %u",n);
    std::printf(", last nonnegative %u. Inputs %lld, images %lld.\n",
                last_nonnegative,(long long)inputs,(long long)images);
    return !(top==15 && maxima==std::vector<uint32_t>({195,403,434}) && last_nonnegative==686);
}
