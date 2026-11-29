#include <algorithm>
#include <bit>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <vector>

using Count = __int128_t;
using Cycle = std::vector<int>;

std::vector<Cycle> allCycles(int n) {
    std::vector<Cycle> result;
    for (int length = 2; length <= n; ++length) {
        Cycle cycle(length);
        auto enumerate = [&](auto&& self, int pos, int room) -> void {
            if (pos == length) {
                if (length == 2 && cycle[0] && cycle[1]) return;
                Cycle rotation = cycle;
                for (int i = 1; i < length; ++i) {
                    std::rotate(rotation.begin(), rotation.begin() + 1, rotation.end());
                    if (rotation < cycle) return;
                }
                result.push_back(cycle);
                return;
            }
            for (int leaves = 0; leaves <= room; ++leaves) {
                cycle[pos] = leaves;
                self(self, pos + 1, room - leaves);
            }
        };
        enumerate(enumerate, 0, n - length);
    }
    return result;
}

int size(const Cycle& c) {
    int n=c.size();
    for (int i:c) n+=i;
    return n;
}

Count connected(const std::vector<int>& h) {
    const int n=h.size(), limit=1<<n;
    std::vector<Count> any(limit), conn(limit);
    any[0]=1;
    for (int s=1;s<limit;++s) {
        const int k=std::popcount((unsigned)s), least=s&-s;
        Count a=1;
        for (int i=0;i<n;++i)
            if (s&(1<<i)) a *= k-1-((s>>h[i])&1);
        any[s]=a;
        // Choose the component of the least element via its complement.
        const int rest=s^least;
        for (int t=rest;t;t=(t-1)&rest)
            a-=any[t]*conn[s^t];
        conn[s]=a;
    }
    return conn.back();
}

void print(Count a) {
    if (a<0) {std::cout<<'-';print(-a);return;}
    if (a>=10) print(a/10);
    std::cout<<int(a%10);
}

int main(int argc, char** argv) {
    int top=argc>1?std::atoi(argv[1]):12;
    if (top<3 || top>18) return 1;
    for (int n=3;n<=top;++n) {
        const auto cycles=allCycles(n);
        std::vector<int> h; Count best=0; int winners=0, types=0;
        auto search = [&](auto&& self, unsigned first, int room) -> void {
            if (room==0) {
                ++types; Count c=connected(h);
                if (c>best) {best=c; winners=0;}
                if (c==best) ++winners;
                return;
            }
            for (unsigned j=first;j<cycles.size();++j) {
                const auto& c=cycles[j];
                const int cost=size(c);
                if (cost>room) continue;
                int start=h.size();
                for (int i=0;i<(int)c.size();++i) h.push_back(start+(i+1)%c.size());
                for (int i=0;i<(int)c.size();++i)
                    for (int k=0;k<c[i];++k) h.push_back(start+i);
                self(self,j,room-cost);
                h.resize(start);
            }
        };
        search(search,0,n);
        std::vector<int> star(n,0); star[0]=1;
        std::cout<<n<<" "<<types<<" "<<winners<<" ";print(best);std::cout<<" ";print(connected(star));std::cout<<std::endl;
    }
}
