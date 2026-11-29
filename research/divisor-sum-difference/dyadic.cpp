#include <algorithm>
#include <bit>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <vector>
#include <cinttypes>
#include <cassert>

constexpr uint32_t N=300000000, small=65535, width=1024;
std::vector<uint32_t> prime;
std::vector<uint64_t> images((uint64_t(N)+64)/64,0);
std::vector<uint32_t> bins(N/width+1), tiny(small+1);

void visit(uint32_t first,uint32_t sig){
  for(uint32_t i=first;i<prime.size();++i){
    uint32_t p=prime[i];
    if(p>=N/sig)break;
    for(uint64_t geom=p+1;geom<=N/sig;geom=1+geom*p){
      uint32_t next=sig*geom;
      ++bins[next/width];
      if(next<=small)++tiny[next];
      images[next/64]|=uint64_t(1)<<(next%64);
      if(uint64_t(next)*(p+1)<=N)visit(i+1,next);
    }
  }
}

int main(){
  std::vector<bool> is_prime(N,true);
  for(uint32_t p=2;uint64_t(p)*p<N;++p)if(is_prime[p])
    for(uint32_t j=p*p;j<N;j+=p)is_prime[j]=false;
  for(uint32_t p=2;p<N;++p)if(is_prime[p])prime.push_back(p);
  is_prime.clear();is_prime.shrink_to_fit();
  bins[0]=tiny[1]=1;
  images[0]=2;
  visit(0,1);
  uint32_t count=0, image=0, blocks=0;
  int64_t worst=-int64_t(N);
  uint32_t at=0;
  for (uint32_t n=1;n<=1023;++n) { count+=tiny[n]; image+=!!tiny[n]; }
  for(uint32_t k=4;k<=22;++k){
    uint32_t width2=uint32_t(1)<<k;
    for(uint32_t b=64;b<128;++b){
      const uint32_t lo=b*width2;
      if(lo>=N)break;
      const uint32_t hi=std::min(N-1,lo+width2-1);
      if(hi<=small){
        for(uint32_t n=lo;n<=hi;++n){count+=tiny[n];image+=!!tiny[n];}
      } else {
        assert(lo%width==0);
        for(uint32_t j=lo/width;j<=hi/width;++j)count+=bins[j];
        for(uint32_t j=lo/64;j<=hi/64;++j)image+=std::popcount(images[j]);
      }
      const int64_t bound=int64_t(count)+image-lo;
      assert(bound<0);
      if(bound>worst){worst=bound;at=lo;}
      ++blocks;
    }
  }
  std::printf("blocks=%u maximum upper bound=%" PRId64 " at %u\n",blocks,worst,at);
}
