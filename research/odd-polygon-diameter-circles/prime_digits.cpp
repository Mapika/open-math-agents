// Normalize a primitive endpoint tuple at its first unit coordinate and lift one digit.
#include <algorithm>
#include <array>
#include <cassert>
#include <fstream>
#include <iostream>
#include <numeric>
#include <set>
#include <vector>

using Row = std::array<int,6>;

bool read(std::istream& input, Row& row) {
    for (int& x : row) if (!(input >> x)) return false;
    return true;
}

int main(int argc, char** argv) {
    assert(argc == 6);
    int p = std::stoi(argv[1]), q = std::stoi(argv[2]), order = p*q;
    std::ifstream terms(argv[3]), parents(argv[4]);
    std::ofstream output(argv[5]);
    assert(terms && parents && output && (p == 3 || p == 5));
    std::vector<std::pair<Row,int>> support;
    Row v, y;
    int weight;
    while (read(terms,v) && terms >> weight) support.emplace_back(v,weight);
    assert(support.size() == 657);
    int tested = 0, zeros = 0, candidates = 0;
    std::vector<int> coeff(order);
    while (read(parents,y)) {
        int anchor = 0;
        while (anchor < 6 && y[anchor] % p == 0) ++anchor;
        assert(y[0] == 0 && anchor < 6 && y[anchor] == 1);
        for (int lift=0; lift<p*p*p*p; ++lift) {
            Row x=y;
            int digits=lift;
            for (int j=1; j<6; ++j) if (j != anchor) {
                x[j] += q*(digits%p);
                digits /= p;
            }
            std::fill(coeff.begin(),coeff.end(),0);
            for (const auto& [m,c] : support) {
                int pair = std::inner_product(m.begin(),m.end(),x.begin(),0);
                coeff[(pair % order + order) % order] += c;
            }
            ++tested;
            bool zero=true, candidate=true;
            for (int j=0; j<order; ++j) {
                if (coeff[j] != coeff[j%q]) zero=false;
                if (coeff[j]%p) candidate=false;
            }
            if (zero) {
                ++zeros;
                assert(std::set<int>(x.begin(),x.end()).size() < 6);
            }
            if (candidate) {
                ++candidates;
                for (int z : x) output << z << ' ';
                output << '\n';
            }
        }
    }
    std::cout << tested << ' ' << zeros << ' ' << candidates << '\n';
}
