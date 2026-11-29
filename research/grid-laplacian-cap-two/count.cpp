// Exhaustively count the cap-two integer Dirichlet fields in Alkauskas's A395110 conjecture.
#include <algorithm>
#include <charconv>
#include <cmath>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <limits>
#include <numeric>
#include <stdexcept>
#include <string>
#include <vector>

using Integer = std::int64_t;
using Count = std::uint64_t;
using std::vector;

static Integer floor_div(Integer x, Integer y) { return x/y - (x%y < 0); }
static Integer ceil_div(Integer x, Integer y) { return -floor_div(-x,y); }
static void increment(Count& x) {
    if (x == std::numeric_limits<Count>::max()) throw std::overflow_error("counter overflow");
    ++x;
}

struct Enumeration {
    const int n, cells, cap;
    vector<int> position, value;
    vector<vector<int>> neighbor, completed;
    vector<vector<std::pair<int,Integer>>> earlier;
    vector<Integer> diagonal, lower, upper;
    Count nodes=0, solutions=0, asymmetric=0;

    explicit Enumeration(int side) : n(side), cells(n*n), cap((n+1)*(n+1)/4),
            position(cells), value(cells), neighbor(cells), completed(cells), earlier(cells),
            diagonal(cells), lower(cells), upper(cells) {
        vector<int> order(cells);
        std::iota(order.begin(),order.end(),0);
        auto key = [this](int i) { return std::pair{i/n+i%n,i/n}; };
        std::sort(order.begin(),order.end(),[&](int a,int b){return key(a)<key(b);});
        for (int k=0; k<cells; ++k) position[order[k]]=k;
        for (int site=0; site<cells; ++site) {
            int k=position[site], last=k;
            for (int s : {site-n,site+n,site-1,site+1}) {
                if (s<0 || s>=cells || std::abs(s/n-site/n)+std::abs(s%n-site%n)!=1) continue;
                neighbor[k].push_back(position[s]);
                last=std::max(last,position[s]);
            }
            completed[last].push_back(k);
        }
        build_certificates();
    }

    void build_certificates() {
        constexpr Integer scale=Integer{1}<<24;
        vector<vector<double>> schur(cells,vector<double>(cells));
        vector<vector<double>> weights(cells,vector<double>(cells));
        for (int i=0; i<cells; ++i) {
            schur[i][i]=4; weights[i][i]=1;
            for (int j:neighbor[i]) schur[i][j]=-1;
        }
        // Floating-point elimination proposes multipliers. Only their verified integer versions
        // below enter the search inequalities.
        for (int k=cells-1; k>=0; --k) {
            for (int i=0; i<k; ++i) {
                if (schur[i][k]==0) continue;
                double ratio=schur[i][k]/schur[k][k];
                for (int j=0; j<k; ++j) schur[i][j]-=ratio*schur[k][j];
                for (int j=k; j<cells; ++j) weights[i][j]-=ratio*weights[k][j];
            }
        }
        for (int i=0; i<cells; ++i) {
            vector<Integer> w(cells);
            for (int j=i; j<cells; ++j) {
                if (!std::isfinite(weights[i][j])) throw std::runtime_error("nonfinite multiplier");
                w[j]=std::llround(scale*std::clamp(weights[i][j],0.0,1.0));
                if (w[j]<0 || w[j]>scale) throw std::runtime_error("invalid multiplier");
                upper[i]+=2*w[j];
            }
            for (int j=0; j<cells; ++j) {
                Integer coefficient=4*w[j];
                for (int s:neighbor[j]) coefficient-=w[s];
                if (j<i && coefficient!=0) earlier[i].emplace_back(j,coefficient);
                if (j==i) diagonal[i]=coefficient;
                if (j>i && coefficient>0) lower[i]-=cap*coefficient;
                if (j>i && coefficient<0) upper[i]-=cap*coefficient;
            }
            if (diagonal[i]<=0) throw std::runtime_error("nonpositive pivot");
        }
    }

    void visit(int k) {
        increment(nodes);
        if (k==cells) {
            increment(solutions);
            for (int x=0; x<n; ++x) for (int y=0; y<n; ++y) {
                int v=value[position[x*n+y]];
                if (v!=value[position[y*n+x]] || v!=value[position[(n-1-x)*n+y]]) {
                    increment(asymmetric);
                    return;
                }
            }
            return;
        }
        Integer base=0;
        for (auto [j,c]:earlier[k]) base-=c*value[j];
        Integer lo=std::max<Integer>(0,ceil_div(base+lower[k],diagonal[k]));
        Integer hi=std::min<Integer>(cap,floor_div(base+upper[k],diagonal[k]));
        for (int t:completed[k]) {
            if (t==k) {
                Integer sum=0;
                for (int j:neighbor[t]) sum+=value[j];
                lo=std::max(lo,ceil_div(sum,4));
                hi=std::min(hi,floor_div(sum+2,4));
            } else {
                Integer rest=4*value[t];
                for (int j:neighbor[t]) if(j!=k) rest-=value[j];
                lo=std::max(lo,rest-2);
                hi=std::min(hi,rest);
            }
        }
        for (Integer v=lo; v<=hi; ++v) { value[k]=static_cast<int>(v); visit(k+1); }
    }
};

int main(int argc,char** argv) {
    if (argc!=2) return 2;
    std::string arg=argv[1];
    int n=0;
    auto parse=std::from_chars(arg.data(),arg.data()+arg.size(),n);
    if (parse.ec!=std::errc{} || parse.ptr!=arg.data()+arg.size() || n<1 || n>16) return 2;
    Enumeration search(n);
    search.visit(0);
    std::cout << "n=" << n << " nodes=" << search.nodes << " total=" << search.solutions
              << " asymmetric=" << search.asymmetric << '\n';
}
