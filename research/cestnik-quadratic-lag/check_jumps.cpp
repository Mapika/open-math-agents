// Exact finite replay of the positive-index recurrence. The ring keeps precisely
// the last 2^25 entries; an unavailable parent rejects the run.
#include <algorithm>
#include <charconv>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <limits>
#include <vector>
int main(int argc, char** argv){
  const std::uint64_t N=argc==2?std::strtoull(argv[1],nullptr,10):(1ULL<<31);
  constexpr std::uint64_t width=1ULL<<25;
  std::vector<std::uint16_t> row(width);
  unsigned previous=0,up=0,down=0;
  for(std::uint64_t n=6;n<=N;n++){
    const std::uint64_t lag=5+std::uint64_t(previous)*previous;
    if(lag>=n || lag>=width){std::fprintf(stderr,"unavailable parent at %llu\n",(unsigned long long)n);return 1;}
    unsigned current=1+row[(n-lag)&(width-1)];
    if(current>std::numeric_limits<std::uint16_t>::max())return 1;
    if(current>previous+up){up=current-previous;std::printf("up %u at %llu\n",up,(unsigned long long)n);}
    if(previous>current+down){down=previous-current;std::printf("down %u at %llu\n",down,(unsigned long long)n);}
    row[n&(width-1)]=current;
    previous=current;
    if(!(n&(n-1))||n==N){std::printf("%llu a=%u Dplus=%u Dminus=%u\n",(unsigned long long)n,current,up,down);std::fflush(stdout);}
  }
}
