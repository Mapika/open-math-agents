// Integral cyclotomic coefficient tests for the diameter-circle residual at 121 and 1331.
#include <algorithm>
#include <array>
#include <cassert>
#include <iostream>
#include <vector>

using Row = std::array<int,6>;
constexpr int p=11, square=p*p;
struct Term {Row exponent; int coefficient, digit;};
using Groups = std::vector<std::vector<Term>>;

int mod(int a,int m) {
    int r=a%m;
    return r<0 ? r+m : r;
}

int dot(const Row& a,const Row& b) {
    int result=0;
    for(int j=0;j<6;++j) result+=a[j]*b[j];
    return result;
}

Row read_row() {
    Row row{};
    for(int& t:row) std::cin>>t;
    assert(std::cin);
    return row;
}

// Partition monomials by exponent modulo N, and store the next base-11 digit.
Groups bins(const std::vector<Term>& terms,const Row& y,int N) {
    Groups result(N);
    for(Term t:terms) {
        int exponent=mod(dot(t.exponent,y),p*N);
        t.digit=exponent/N;
        result[exponent%N].push_back(t);
    }
    result.erase(std::remove_if(result.begin(),result.end(),
        [](const auto& bin){return bin.empty();}),result.end());
    std::sort(result.begin(),result.end(),
        [](const auto& a,const auto& b){return a.size()<b.size();});
    return result;
}

std::array<int,p> coefficients(const std::vector<Term>& bin,const Row& z) {
    std::array<int,p> sums{};
    for(const Term& t:bin)
        sums[mod(t.digit+dot(t.exponent,z),p)]+=t.coefficient;
    return sums;
}

bool constant(const std::array<int,p>& sums) {
    return std::all_of(sums.begin(),sums.end(),[&](int a){return a==sums[0];});
}

bool distinct(Row y) {
    std::sort(y.begin(),y.end());
    return std::adjacent_find(y.begin(),y.end())==y.end();
}

Row digits(int code,int anchor) {
    Row z{};
    for(int j=0;j<5;++j) if(j!=anchor) {z[j]=code%p; code/=p;}
    return z;
}

Row lift(Row y,const Row& z,int N) {
    for(int j=0;j<6;++j) y[j]+=N*z[j];
    return y;
}

struct Count {int tried=0,zero=0,distinct_zero=0;};

void cube(const std::vector<Term>& terms,const Row& y,int anchor,Count& count) {
    Groups groups=bins(terms,y,square);
    for(int code=0;code<square*square;++code) {
        ++count.tried;
        Row z=digits(code,anchor);
        bool vanishes=true;
        for(const auto& bin:groups) if(!constant(coefficients(bin,z))) {
            vanishes=false;
            break;
        }
        if(vanishes) {
            ++count.zero;
            count.distinct_zero+=distinct(lift(y,z,square));
        }
    }
}

int main() {
    int direction_count;
    std::cin>>direction_count;
    assert(direction_count==479);
    std::vector<Term> terms;
    for(int j=0;j<657;++j) {
        Row row=read_row();
        int c;
        std::cin>>c;
        terms.push_back({row,c,0});
    }
    Count squares,cubes;
    int survivors=0;
    for(int d=0;d<direction_count;++d) {
        Row x=read_row();
        int anchor=0;
        while(anchor<6 && x[anchor]==0) ++anchor;
        assert(anchor<5 && x[anchor]==1 && x[5]==0);
        Groups groups=bins(terms,x,p);
        for(int code=0;code<square*square;++code) {
            ++squares.tried;
            Row z=digits(code,anchor);
            bool square_zero=true,cube_possible=true;
            for(const auto& bin:groups) {
                auto sums=coefficients(bin,z);
                if(!constant(sums)) square_zero=false;
                for(int c:sums) if(c%p) {cube_possible=false;break;}
                if(!square_zero && !cube_possible) break;
            }
            Row y=lift(x,z,p);
            if(square_zero) {
                ++squares.zero;
                squares.distinct_zero+=distinct(y);
            }
            if(cube_possible) {
                ++survivors;
                cube(terms,y,anchor,cubes);
            }
        }
    }
    std::cout<<"directions "<<direction_count
             <<"\nsquare assignments "<<squares.tried<<" zeros "<<squares.zero
             <<" six-distinct zeros "<<squares.distinct_zero
             <<"\ncube projections "<<survivors
             <<"\ncube assignments "<<cubes.tried<<" zeros "<<cubes.zero
             <<" six-distinct zeros "<<cubes.distinct_zero<<"\n";
    assert(squares.tried==7013039 && squares.zero==10600 && squares.distinct_zero==0);
    assert(survivors==10600 && cubes.tried==155194600 && cubes.zero==1327740 && cubes.distinct_zero==0);
}
