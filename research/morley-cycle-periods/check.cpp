#include <iostream>
#include <cstdint>
#include <numeric>
#include <map>
#include <cassert>

// Input gives the largest possible minimum of either member of a collision,
// at each lifted odd parameter; generation uses integer exponentiation.
int main(int argc, char **argv) {
  unsigned period = std::stoul(argv[1]);
  std::uint64_t g, bound, nseeds = 0, ncycles = 0;
  std::map<std::uint64_t,std::pair<unsigned,unsigned>> rates;
  while (std::cin >> g >> bound) {
    assert((g&1) && g>1 && bound<UINT64_MAX/2);
    for (std::uint64_t x = g+2; x <= bound; x+=2) {
      // A minimum is odd. Odd g means g+2 is the first odd candidate.
      ++nseeds;
      unsigned __int128 y = x;
      unsigned odds = 0;
      for (unsigned t = 1; t <= period; ++t) {
        if (y&1) {
          if (y>(~(unsigned __int128)0)/3) { std::cerr << "overflow"; return 2; }
          y = (3*y-g)/2; ++odds;
        } else y/=2;
        if (y<x) break;
        if (y==x) {
          auto k = g/std::gcd(x,g);
          if (k==1) break;
          ++ncycles;
          auto [it,inserted] = rates.emplace(k,std::pair{odds,t});
          if (!inserted && it->second.first*t != odds*it->second.second) {
             std::cout << "differing proportions, k=" << k << " minimum=" << x/std::gcd(x,g) << " odds=" << odds << " period=" << t << '\n';
             return 1;
          }
          break;
        }
      }
    }
  }
  std::cout << "seeds=" << nseeds << " reduced cycles with multiplicity=" << ncycles << " reduced k=" << rates.size() << '\n';
}
