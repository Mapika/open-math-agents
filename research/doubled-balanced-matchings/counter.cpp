#include <array>
#include <vector>
#include <cstdio>
#include <cstdint>
std::array<int,12> occupied{};
std::vector<std::array<int,3>> states;
unsigned long long visit(int row) {
    if(row==12) return 1;
    const int c1=row,c2=(row+1)%12,c3=(row+4)%12;
    auto &m1=occupied[c1], &m2=occupied[c2], &m3=occupied[c3];
    unsigned long long total=0;
    for(const auto &s:states) {
       if((m1&s[0]) || (m2&s[1]) || (m3&s[2])) continue;
       m1 ^= s[0]; m2 ^= s[1]; m3 ^= s[2];
       total += visit(row+1);
       m1 ^= s[0]; m2 ^= s[1]; m3 ^= s[2];
       if(row==0) break;
    }
    return total;
}
int main() {
 for(int a=0; a<64; ++a) for(int b=0; b<64; ++b) {
  if(__builtin_popcount(a)!=2 || __builtin_popcount(b)!=2 || (a&b)) continue;
  states.push_back({a,b,63^a^b});
 }
 auto v=visit(0); std::printf("%zu x %llu = %llu\n",states.size(),v,v*states.size());
 return v==156856 ? 0:1;
}
