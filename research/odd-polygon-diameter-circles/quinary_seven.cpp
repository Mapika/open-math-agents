// Quinary conductor census, adapted from the published ternary axis certificate.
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

// Try kernel vectors via Cramer's rule, dividing out common powers of five.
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
        while((d/power)%5==0) power*=5;
        Wide h{};
        for(int j=0;j<5;++j) h[j]=d*y[j];
        for(int j=0;j<r;++j) {
            Matrix replaced=b;
            for(int i=0;i<r;++i) replaced[i][j]=dot(basis.original[i],y);
            h[cols[j]]-=determinant(replaced,r);
        }
        bool congruent=true;
        int scalar=1;
        while(mod(scalar*(d/power),5)!=1) ++scalar;
        for(int j=0;j<5;++j) {
            if(h[j]%power) { congruent=false; break; }
            h[j]=scalar*(h[j]/power);
            if(mod(h[j]-y[j],5)) { congruent=false; break; }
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
extern "C" void project(int q, const char* termpath, const char* parentpath, const char* exactpath, const char* highpath, int* counts) {
     assert(q==5||q==25||q==125||q==625);
    std::ifstream tf(termpath),parents(parentpath);
    std::ofstream exact(exactpath),higher(highpath);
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
        while(pivot<5 && y[pivot]%5==0) ++pivot;
        assert(pivot<5&&y[pivot]==1);
        for(int code=0;code<(q==5?1:625);++code) {
            Vec z=y;
            if(q>5) {
                int h=code;
                for(int j=0;j<5;++j) if(j!=pivot) { z[j]+=(q/5)*(h%5); h/=5; }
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
                if((b.sum-bins[j%(q/5)].sum)%7) exact_ok=false;
                if(3*b.max_positive>b.positive+2*b.negative ||
                   3*b.max_negative>b.negative+2*b.positive) trace_ok=false;
            }
            if(exact_ok) { write(exact,z); ++terminal; }
            if(!trace_ok) continue;
            if(has_shift(terms,lane,bins,z)) { ++shifted; continue; }
            write(higher,z); ++continued;
        }
    }
    counts[0]=examined; counts[1]=terminal; counts[2]=continued; counts[3]=shifted;
}

// First-digit character recursion, from the joint 3,5 verifier, extended to 7.
// Exact first-digit necessary conditions for rational Laurent sums.
#include <algorithm>
#include <cassert>

struct DigitBin {
    int count = 0;
    int positive = 0;
    int negative = 0;
    int greatest_positive = 0;
    int greatest_negative = 0;

    void add(int c) {
        ++count;
        if (c > 0) {
            positive += c;
            greatest_positive = std::max(greatest_positive, c);
        } else {
            negative -= c;
            greatest_negative = std::max(greatest_negative, -c);
        }
    }

    int total() const { return positive - negative; }

    bool can_vanish(int pure_prime) const {
        if (count == 0) return true;
        if (pure_prime && total() % pure_prime != 0) return false;
        if (!pure_prime && count < 5 && total() % 3 != 0) return false;
        if (count <= 2 && total() != 0) return false;
        const int k = pure_prime ? pure_prime : 3;
        return k * greatest_positive <= positive + (k - 1) * negative &&
               k * greatest_negative <= negative + (k - 1) * positive;
    }
};

// Each row of words, forced or comparisons has rank entries. The caller checks
// coefficient mass < 10^6 per sum. Dot products use 64 bits for at most five
// signed 32-bit coordinates multiplied by single base-3 or base-5 digits.
extern "C" void screen(int p, int other, int rank, int count, const int* offsets,
                       const int* words, const int* coeff, const int* forced,
                       int forced_count, const int* comparisons, int comparison_count,
                       int* result) {
    assert(1 <= rank && rank <= 5 && (p == 3 || p == 5 || p == 7));
    assert(other == 0 || other == 3 || other == 5);
    int limit = 1;
    for (int i = 0; i < rank; ++i) limit *= p;
    for (int code = 1; code < limit; ++code) {
        int digits[5] = {}, last = 0, rest = code;
        for (int i = 0; i < rank; ++i) {
            digits[i] = rest % p;
            if (digits[i]) last = digits[i];
            rest /= p;
        }
        if (last != 1) continue;
        auto value = [&](const int* v) {
            long long sum = 0;
            for (int i = 0; i < rank; ++i)
                sum += static_cast<long long>(v[i]) * digits[i];
            return static_cast<int>((sum % p + p) % p);
        };
        bool conflicts = false;
        for (int i = 0; i < forced_count; ++i)
            if (value(forced + rank * i)) { conflicts = true; break; }
        if (conflicts) continue;

        bool exact = true, higher = true;
        if (!other)
            for (int i = 0; i < comparison_count; ++i)
                if (!value(comparisons + rank * i)) { exact = false; break; }
        for (int j = 0; j < count && (exact || higher); ++j) {
            DigitBin bins[7];
            for (int i = offsets[j]; i < offsets[j+1]; ++i)
                bins[value(words + rank * i)].add(coeff[i]);
            for (int i = 0; i < p; ++i) {
                const int difference = bins[i].total() - bins[0].total();
                if (other ? difference % other != 0 : difference != 0) exact = false;
                if (!bins[i].can_vanish(other ? 0 : p)) higher = false;
            }
        }
        result[code] = int(exact) + 2 * int(higher);
    }
}
