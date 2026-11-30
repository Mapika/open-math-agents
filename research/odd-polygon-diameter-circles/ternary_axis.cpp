// Projected six-endpoint tests for the families q=9,27,81,243.
// A linear rejection always rechecks the proposed integer vector on every term.
#include <algorithm>
#include <array>
#include <cassert>
#include <fstream>
#include <iostream>
#include <vector>

using Vec = std::array<int,5>;
using Wide = std::array<long long,5>;
using Matrix = std::array<Wide,5>;
struct Term { Vec v; int c; };
struct Bin {
    int first=-1, sum=0, positive=0, negative=0, max_positive=0, max_negative=0;
};

template<class T> long long dot(const Vec& v, const T& x) {
    long long s=0;
    for(int j=0;j<5;++j) s+=v[j]*x[j];
    return s;
}
int mod(long long n,int q) { return int((n%q+q)%q); }

struct Basis {
    static constexpr int prime=65521;
    int rank=0;
    std::array<Vec,5> original{}, echelon{};
    void add(const Vec& v) {
        Vec w=v;
        for(int j=0;j<5;++j) {
            int a=w[j];
            if(!a) continue;
            Vec& e=echelon[j];
            if(!e[j]) { e=w; original[rank++]=v; return; }
            for(int k=j+1;k<5;++k)
                w[k]=mod(1LL*w[k]*e[j]-1LL*a*e[k],prime);
        }
    }
};

long long determinant(const Matrix& m,int n) {
    if(n==0) return 1;
    std::array<int,5> perm{0,1,2,3,4};
    long long d=0;
    do {
        long long t=1;
        for(int i=0;i<n;++i) {
            t*=m[i][perm[i]];
            for(int j=0;j<i;++j) if(perm[j]>perm[i]) t=-t;
        }
        d+=t;
    } while(std::next_permutation(perm.begin(),perm.begin()+n));
    return d;
}

// Try kernel vectors via Cramer's rule, dividing out common powers of three.
// The correctness of the sieve needs only the two checks immediately before return true.
bool has_shift(const std::vector<Term>& terms,const std::vector<int>& lane,
               const std::vector<Bin>& bins,const Vec& y) {
    Basis basis;
    for(std::size_t i=0;i<terms.size()&&basis.rank<5;++i) {
        const Vec& anchor=terms[bins[lane[i]].first].v;
        Vec v=terms[i].v;
        for(int j=0;j<5;++j) v[j]-=anchor[j];
        basis.add(v);
    }
    int r=basis.rank;
    if(r==5) return false;
    for(int mask=0;mask<32;++mask) {
        std::vector<int> cols;
        for(int j=0;j<5;++j) if(mask&(1<<j)) cols.push_back(j);
        if(int(cols.size())!=r) continue;
        Matrix b{};
        for(int i=0;i<r;++i) for(int j=0;j<r;++j) b[i][j]=basis.original[i][cols[j]];
        long long d=determinant(b,r);
        if(!d) continue;
        long long power=1;
        while((d/power)%3==0) power*=3;
        Wide h{};
        for(int j=0;j<5;++j) h[j]=d*y[j];
        for(int j=0;j<r;++j) {
            Matrix replaced=b;
            for(int i=0;i<r;++i) replaced[i][j]=dot(basis.original[i],y);
            h[cols[j]]-=determinant(replaced,r);
        }
        bool congruent=true;
        int scalar=mod(d/power,3);  // Its own inverse modulo three.
        for(int j=0;j<5;++j) {
            if(h[j]%power) { congruent=false; break; }
            h[j]=scalar*(h[j]/power);
            if(mod(h[j]-y[j],3)) { congruent=false; break; }
        }
        if(!congruent) continue;
        bool constant=true;
        for(std::size_t i=0;i<terms.size();++i) {
            const Vec& anchor=terms[bins[lane[i]].first].v;
            if(dot(terms[i].v,h)!=dot(anchor,h)) { constant=false; break; }
        }
        if(constant) return true;
    }
    return false;
}

void write(std::ostream& out,const Vec& y) {
    out << 0;
    for(int k:y) out << ' ' << k;
    out << '\n';
}
int main(int argc,char** argv) {
    assert(argc==6);
    int q=std::stoi(argv[1]); assert(q==9||q==27||q==81||q==243);
    std::ifstream tf(argv[2]),parents(argv[3]);
    std::ofstream exact(argv[4]),higher(argv[5]);
    assert(tf&&parents&&exact&&higher);
    std::vector<Term> terms;
    Term t{};
    while(tf>>t.v[0]>>t.v[1]>>t.v[2]>>t.v[3]>>t.v[4]>>t.c) {
        assert(t.c&&std::abs(t.c)<=48);
        for(int a:t.v) assert(std::abs(a)<=4);
        terms.push_back(t);
    }
    assert(terms.size()==657);
    int zero,examined=0,terminal=0,continued=0,shifted=0;
    Vec y;
    while(parents>>zero>>y[0]>>y[1]>>y[2]>>y[3]>>y[4]) {
        assert(zero==0);
        int pivot=0;
        while(pivot<5 && y[pivot]%3==0) ++pivot;
        assert(pivot<5&&y[pivot]==1);
        for(int code=0;code<(q==9?1:81);++code) {
            Vec z=y;
            if(q>9) {
                int h=code;
                for(int j=0;j<5;++j) if(j!=pivot) { z[j]+=(q/3)*(h%3); h/=3; }
            }
            ++examined;
            std::vector<Bin> bins(q);
            std::vector<int> lane(terms.size());
            for(std::size_t i=0;i<terms.size();++i) {
                lane[i]=mod(dot(terms[i].v,z),q);
                Bin& b=bins[lane[i]];
                if(b.first<0) b.first=int(i);
                int c=terms[i].c;
                b.sum+=c;
                if(c>0) { b.positive+=c; b.max_positive=std::max(b.max_positive,c); }
                else { b.negative-=c; b.max_negative=std::max(b.max_negative,-c); }
            }
            bool exact_ok=true,trace_ok=true;
            for(int j=0;j<q;++j) {
                const Bin& b=bins[j];
                if((b.sum-bins[j%(q/3)].sum)%5) exact_ok=false;
                if(3*b.max_positive>b.positive+2*b.negative ||
                   3*b.max_negative>b.negative+2*b.positive) trace_ok=false;
            }
            if(exact_ok) { write(exact,z); ++terminal; }
            if(!trace_ok) continue;
            if(has_shift(terms,lane,bins,z)) { ++shifted; continue; }
            write(higher,z); ++continued;
        }
    }
    std::cout << examined << ' ' << terminal << ' ' << continued << ' ' << shifted << '\n';
}
