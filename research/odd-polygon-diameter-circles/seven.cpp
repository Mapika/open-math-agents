// Evaluate all primitive order-49 lifts; retain the candidates for larger orders.
#include <algorithm>
#include <array>
#include <cassert>
#include <fstream>
#include <iostream>
#include <numeric>
#include <set>
#include <vector>

using Row = std::array<int, 6>;

bool read_row(std::istream& input, Row& v) {
    for (int& x : v) if (!(input >> x)) return false;
    return true;
}

int main() {
    constexpr int prime = 7, order = 49;
    std::ifstream input("terms"), dirs("directions");
    std::ofstream higher("ys");
    std::vector<std::pair<Row,int>> terms;
    Row v, d;
    int weight;
    while (read_row(input,v) && input >> weight) terms.emplace_back(v,weight);
    assert(terms.size() == 657 && dirs && higher);

    int tested = 0, square_zeros = 0, distinct_zeros = 0, survivors = 0, integral_zeros = 0;
    std::array<int,7> distinct_counts{};
    while (read_row(dirs,d)) {
        int anchor = 0;
        while (anchor < 6 && d[anchor] == 0) ++anchor;
        assert(d[0] == 0 && anchor < 6 && d[anchor] == 1);
        for (int lift = 0; lift < prime*prime*prime*prime; ++lift) {
            Row x = d;
            int digits = lift;
            for (int j=1; j<6; ++j) if (j != anchor) {
                x[j] += prime * (digits % prime);
                digits /= prime;
            }
            std::array<int,order> coefficients{};
            for (const auto& [exponent, coeff] : terms) {
                int e = std::inner_product(x.begin(),x.end(),exponent.begin(),0);
                coefficients[(e % order + order) % order] += coeff;
            }
            ++tested;
            bool zero = true, candidate = true;
            for (int j=0; j<order; ++j) {
                if (coefficients[j] != coefficients[j%prime]) zero = false;
                if (coefficients[j] % prime != 0) candidate = false;
            }
            int distinct = std::set<int>(x.begin(),x.end()).size();
            if (zero) { ++square_zeros; distinct_zeros += distinct == 6; }
            if (candidate) {
                ++survivors;
                ++distinct_counts[distinct];
                integral_zeros += std::all_of(coefficients.begin(),coefficients.end(),
                                               [](int a){return a == 0;});
                for (int value : x) higher << value << ' ';
                higher << '\n';
            }
        }
    }
    assert(tested == 266511 && square_zeros == 2296 && distinct_zeros == 0);
    assert(survivors == 2296 && integral_zeros == 2296);
    std::cout << tested << " order-49 lifts, " << square_zeros << " zeros, "
              << distinct_zeros << " with six distinct endpoints, "
              << survivors << " candidates for higher orders\n";
}
