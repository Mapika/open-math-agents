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
  uint32_t count=0, image=0,nonnegative=0;
  int64_t mx=-1;
  std::vector<uint32_t> maxima;
  for(uint32_t n=1;n<=small;++n){
    count+=tiny[n];
    image+=!!tiny[n];
    int64_t discrepancy=int64_t(count)+image-n;
    if(discrepancy>=0)nonnegative=n;
    if(discrepancy>mx){mx=discrepancy;maxima.clear();}
    if(discrepancy==mx)maxima.push_back(n);
    if(n==686||n==687||n==small)std::printf("n=%u D=%" PRId64 "\n",n,discrepancy);
  }
  std::printf("max=%" PRId64 " attained",mx);for(auto n:maxima)std::printf(" %u",n);
  std::printf("; last nonnegative=%u\n",nonnegative);
  assert(mx==15 && (maxima==std::vector<uint32_t>{195,403,434}) && nonnegative==686);
  int64_t worst=-int64_t(N);
  uint32_t where=0;
  for(uint32_t lo=small+1;lo<=N;lo+=width){
    uint32_t hi=std::min(N,lo+width-1);
    count+=bins[lo/width];
    for(uint32_t j=lo/64;j<=hi/64;++j)image+=std::popcount(images[j]);
    int64_t bound=int64_t(count)+image-lo;
    assert(bound<0);
    if(bound>worst){worst=bound;where=lo;}
  }
  std::printf("worst tail upper bound=%" PRId64 " at lower endpoint %u\n",worst,where);
  std::printf("N=%u count=%u distinct=%u D=%" PRId64 "\n",N,count,image,int64_t(count)+image-N);
}
