// Verify that projection totals give the same preliminary rows for every prime p>=5.
#include <array>
#include <cassert>
#include <fstream>
#include <numeric>
#include <vector>
using Vec=std::array<int,5>;
struct Term {Vec v; int c;};
int main(int argc,char** argv) {
    assert(argc==6);
    int q=std::stoi(argv[1]);
    assert(q==9||q==27||q==81||q==243);
    std::ifstream terms_file(argv[2]), parents(argv[3]), exact(argv[4]);
    std::ofstream count_file(argv[5]);
    std::vector<Term> terms;
    Term term{};
    while(terms_file >> term.v[0] >> term.v[1] >> term.v[2] >> term.v[3] >> term.v[4] >> term.c)
        terms.push_back(term);
    assert(terms.size()==657 && parents && exact && count_file);
    Vec parent;
    int first,rows=0,zero_gcd=0;
    while(parents >> first >> parent[0] >> parent[1] >> parent[2] >> parent[3] >> parent[4]) {
        assert(first==0);
        int anchor=0;
        while(anchor<5 && parent[anchor]%3==0) ++anchor;
        assert(anchor<5 && parent[anchor]==1);
        for(int code=0;code<(q==9?1:81);++code) {
            Vec y=parent;
            if(q>9) {
                int digit=code;
                for(int j=0;j<5;++j) if(j!=anchor) {
                    y[j]+=(q/3)*(digit%3);
                    digit/=3;
                }
            }
            ++rows;
            std::vector<int> totals(q);
            for(const Term& t:terms) {
                int d=std::inner_product(t.v.begin(),t.v.end(),y.begin(),0);
                totals[(d%q+q)%q]+=t.c;
            }
            int g=0;
            for(int i=q/3;i<q;++i) g=std::gcd(g,totals[i]-totals[i%(q/3)]);
            if(!g) {
                ++zero_gcd;
                int origin; assert(exact>>origin && origin==0);
                for(int x:y) {int entry; assert(exact>>entry && entry==x);}
            } else {
                while(g%2==0)g/=2;
                while(g%3==0)g/=3;
                assert(g==1);
            }
        }
    }
    assert(!(exact>>first));
    count_file << rows << ' ' << zero_gcd << '\n';
}
