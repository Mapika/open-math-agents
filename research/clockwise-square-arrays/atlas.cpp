// Enumerate all local boards, building and rejecting subrectangles in row-major order.
// Usage: atlas m, where m (2 through 8) is the number of vertices along each side.
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <map>

namespace {
using Mask = std::uint64_t;
std::array<std::array<int, 8>, 8> grid{};
std::map<Mask, std::uint64_t> counts;
int side;

bool permitted(int a, int b, int c, int d, int e, int f) {
    return (a < b) + (b < c) + (c < d) + (d < e) + (e < f) + (f < a) == 1;
}

void visit(int pos, Mask mask) {
    if (pos == side * side) {
        ++counts[mask];
        return;
    }
    int i = pos / side, j = pos % side;
    for (int v = 0; v < 4; ++v) {
        grid[i][j] = v;
        if (i >= 1 && j >= 2 && !permitted(grid[i-1][j-2], grid[i-1][j-1],
                grid[i-1][j], v, grid[i][j-1], grid[i][j-2])) continue;
        if (i >= 2 && j >= 1 && !permitted(grid[i-2][j-1], grid[i-2][j],
                grid[i-1][j], v, grid[i][j-1], grid[i-1][j-1])) continue;
        Mask next = mask;
        if (i && j) {
            bool constant = grid[i-1][j-1] == v && grid[i-1][j] == v && grid[i][j-1] == v;
            next = 2 * mask + constant;
        }
        visit(pos + 1, next);
    }
}
}

int main(int argc, char** argv) {
    if (argc != 2) return 1;
    side = std::atoi(argv[1]);
    if (side < 2 || side > 8) return 1;
    visit(0, 0);
    for (const auto& [mask, count] : counts) std::cout << mask << ' ' << count << '\n';
}
