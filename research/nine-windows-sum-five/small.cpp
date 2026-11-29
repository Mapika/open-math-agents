// Direct enumeration of sum-five boards for the small widths in A146126.
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <vector>

struct Choice { unsigned bits, weight; };
class BoardCount {
    unsigned n, side, mask;
    static constexpr unsigned target = 0x555, guard = 0x888;
    std::array<std::vector<unsigned>, target + 1> groups;
    std::array<std::vector<Choice>, target + 1> choices;
    std::vector<unsigned> lonely;
    std::array<unsigned, 12> row{};

    bool fits(unsigned w, unsigned remaining) const {
        return (((remaining | guard) - w) & guard) == guard;
    }
    bool valid(unsigned before, unsigned here, unsigned after) const {
        return (lonely[here] & (before ^ here) & (after ^ here)) == 0;
    }
    std::uint64_t interior(unsigned i, unsigned left) {
        if (i == side)
            return left == 0 && valid(row[i-2],row[i-1],row[i])
                             && valid(row[i-1],row[i],row[i+1]);
        std::uint64_t total = 0;
        for (const Choice &c : choices[left]) {
            if (i+1 == side && c.weight != left) continue;
            if (!valid(row[i-2],row[i-1],c.bits)) continue;
            row[i] = c.bits;
            total += interior(i+1,left-c.weight);
        }
        return total;
    }
    std::uint64_t boundary(unsigned i, unsigned left) {
        if (i==2) return interior(2,left);
        std::uint64_t total = 0;
        for (const Choice &c : choices[left]) {
            if (i==1 && !valid(c.bits,row[0],c.bits)) continue;
            row[i] = c.bits;
            for (unsigned lower : groups[c.weight]) {
                if (i==1 && !valid(row[side],lower,row[side])) continue;
                row[i+side] = lower;
                total += boundary(i+1,left-c.weight);
            }
        }
        return total;
    }
public:
    explicit BoardCount(unsigned width) : n(width), side(n-2), mask((1u<<n)-1), lonely(mask+1) {
        for (unsigned bits=0;bits<=mask;++bits) {
            unsigned sameLeft = ~(bits ^ (bits<<1)) & (mask-1);
            unsigned sameRight = ~(bits ^ (bits>>1)) & (mask>>1);
            lonely[bits] = mask & ~(sameLeft | sameRight);
            unsigned weight = 0;
            bool allowed = true;
            for (unsigned j=0;j<3;++j) {
                unsigned s = std::popcount((bits>>j) & ((1u<<side)-1));
                if (s>5) allowed=false;
                weight += s << (4*j);
            }
            if (allowed) groups[weight].push_back(bits);
        }
        for (unsigned r=0;r<=target;++r) {
            if ((r&15)>5 || ((r>>4)&15)>5 || (r>>8)>5) continue;
            for (unsigned w=0;w<=target;++w)
                if (!groups[w].empty() && fits(w,r))
                    for (unsigned bits:groups[w]) choices[r].push_back({bits,w});
        }
    }
    std::uint64_t count() { return boundary(0,target); }
};

int main() {
    for (unsigned n=4;n<=12;++n)
        std::cout << n << ' ' << BoardCount(n).count() << std::endl;
}
