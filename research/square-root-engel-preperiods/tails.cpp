#include <gmpxx.h>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <cmath>
#include <limits>
#include <iostream>
#include <numeric>
#include <vector>

using Nat = uint64_t;

struct Totals {
    Nat pairs=0, preclassified=0, escaped=0, settled=0, successes=0, max_index=0, max_q=0, max_k=0;
};

// For each actual q, only k=h^2 f with q(q+4)=s^2 f, 0<h<s, can end in q.
void test(Nat q,Nat k,Totals& out) {
    ++out.pairs;
    Nat m=std::sqrt(static_cast<long double>(k));
    while ((m+1)*(m+1)<=k) ++m;
    while (m*m>k) --m;
    Nat d=k-m*m;
    assert(d>0);
    if (2*m*m%d==0) {
        ++out.preclassified;
        if (4*m*m/d==q) ++out.successes;
        return;
    }
    Nat depth=1;
    using Wide=__uint128_t;
    if (Wide(d)*(q+1)*(q+1)<Wide(m)*m*(2*q+3)) {
        ++out.escaped;
    } else {
      mpz_class a=d,b=2*m*m,c=m*m;
      for (;;) {
        mpz_class disc=b*b+4*a*c, root;
        mpz_sqrt(root.get_mpz_t(),disc.get_mpz_t());
        mpz_class den=2*a,w=(b+root)/den;
        if (w>q) { ++out.escaped;break; }
        if (b==a*w && c==b) {
            ++out.settled;
            if (w==q) {
                ++out.successes;
                std::cout<<"exception "<<k<<" "<<q<<" "<<depth<<std::endl;
                std::abort();
            }
            break;
        }
        mpz_class A=b*w+c-a*w*w, B=w*(2*a*w-b), C=a*w*w;
        mpz_class common;
        mpz_gcd(common.get_mpz_t(),A.get_mpz_t(),B.get_mpz_t());
        mpz_gcd(common.get_mpz_t(),common.get_mpz_t(),C.get_mpz_t());
        assert(A>0 && B>0 && C>0);
        a=A/common;b=B/common;c=C/common;
        ++depth;
      }
    }
    if(depth>out.max_index) {
        out.max_index=depth;out.max_q=q;out.max_k=k;
    }
}

int main(int argc,char** argv) {
    if(argc<2 || argc>3) return 1;
    Nat Q=std::stoull(argv[1]); assert(Q<=100000000);
    std::vector<uint32_t> factor(Q+5,1),kernel(Q+5);
    for(Nat j=2;j<=Q+4;j++) if(factor[j]==1) {
        for(Nat i=j;i<=Q+4;i+=j) factor[i]=j;
    }
    kernel[1]=1;
    for(Nat j=2;j<=Q+4;j++) {
        Nat p=factor[j], h=j/p;
        kernel[j]= h%p==0 ? kernel[h/p] : kernel[h]*p;
    }
    Totals out;
    Nat first=argc==3 ? std::stoull(argv[2]) : 1; assert(first>=1 && first<=Q);
#pragma omp parallel
    {
      Totals local;
#pragma omp for schedule(dynamic,2048)
      for(Nat q=first;q<=Q;q++) {
        Nat g=std::gcd(kernel[q],kernel[q+4]);
        Nat f=(kernel[q]/g)*(kernel[q+4]/g);
        for(Nat h=1;h*h*f<(q+1)*(q+1);h++) test(q,h*h*f,local);
    }
#pragma omp critical
      {
        out.pairs+=local.pairs;out.escaped+=local.escaped;out.settled+=local.settled;
        out.preclassified+=local.preclassified;out.successes+=local.successes;
        if(local.max_index>out.max_index || (local.max_index==out.max_index && local.max_q<out.max_q)) {
          out.max_index=local.max_index;out.max_q=local.max_q;out.max_k=local.max_k;
        }
      }
    }
    std::cout<<"range "<<first<<" "<<Q<<" pairs "<<out.pairs<<" preclassified "<<out.preclassified
             <<" escaped "<<out.escaped<<" settled "<<out.settled<<" successes "<<out.successes
             <<" max_index "<<out.max_index<<" witness "<<out.max_q<<" "<<out.max_k<<std::endl;
}
