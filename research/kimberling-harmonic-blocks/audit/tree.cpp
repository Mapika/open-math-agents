#include <gmpxx.h>
#include <cstdio>
#include <iostream>
#include <fstream>
#include <array>
#include <stdexcept>
#include <vector>
using Z=mpz_class;
const unsigned bits=4096;
const Z S=Z(1)<<bits;
Z mag(const Z& x){return abs(x);}
Z up(const Z& a,const Z& b){Z z;mpz_cdiv_q(z.get_mpz_t(),a.get_mpz_t(),b.get_mpz_t());return z;}
Z down(const Z& a,const Z& b){Z z;mpz_fdiv_q(z.get_mpz_t(),a.get_mpz_t(),b.get_mpz_t());return z;}
struct I{Z m,r; I():m(0),r(0){} I(Z x,Z e):m(x),r(e){}};
I integer(const Z& z){return I(z*S,0);}
I operator+(const I&a,const I&b){return I(a.m+b.m,a.r+b.r);}
I operator-(const I&a,const I&b){return I(a.m-b.m,a.r+b.r);}
I operator*(const I&a,const I&b){
 return I((a.m*b.m)>>bits,((mag(a.m)*b.r+mag(b.m)*a.r+a.r*b.r)>>bits)+2);
}
I scale(const I&a,const Z& k){return I(k*a.m,mag(k)*a.r);}
I inv(const I& a){
 if(a.m<=a.r)throw std::runtime_error("denominator may vanish");
 Z lo=down(S*S,a.m+a.r),hi=up(S*S,a.m-a.r);
 return I(lo+(hi-lo)/2, (hi-lo+1)/2);
}
const I unit=integer(1);
I L;
std::array<long,90> count{};
using P=std::vector<I>;
void visit(std::vector<Z>& u,const P& b,const P& d,const I& rad){
 size_t n=u.size();
 if(n+1>=count.size())throw std::runtime_error("depth cutoff");
 ++count[n];
 I mid;
 if(n){
  mid=I()-b[n-1];
  for(size_t k=1;k<=n;++k){
   I mult=L*d[k-1]; if(k<n)mult=mult-d[k];
   mid=mid+scale(mult,u[n-k]);
  }
 }
 I wid=L*rad;
 Z left=up(mid.m-mid.r-wid.m-wid.r,S),right=down(mid.m+mid.r+wid.m+wid.r,S);
 for(Z v=left;v<=right;++v){
  if(!n && v<=0)continue;
  if(n==1 && u[0]==1 && v==0)continue;
  I gamma=(integer(v)-mid)*inv(wid);
  if(gamma.m-gamma.r>S || gamma.m+gamma.r< -S)continue;
  if(mag(gamma.m)+gamma.r>=S){std::cerr<<"n="<<n<<" bits(rad)="<<mpz_sizeinbase(gamma.r.get_mpz_t(),2)<<" coeff "<<v<<"\n";throw std::runtime_error("cannot separate boundary coefficient");}
  P nb(n+1),nd(n+1);
  if(!n){nb[0]=gamma;nd[0]=unit;}
  else{
   nb[0]=b[0];nd[0]=d[0];
   for(size_t j=1;j<=n;++j){
    nb[j]=gamma*d[n-j];nd[j]=gamma*b[n-j];
    if(j<n){nb[j]=nb[j]+b[j];nd[j]=nd[j]+d[j];}
   }
  }
  u.push_back(v);visit(u,nb,nd,rad*(unit-gamma*gamma));u.pop_back();
 }
}
int main(int argc,char**argv){
 if(argc!=2)return 1;
 std::ifstream in(argv[1]);Z a,b;in>>a>>b;
 if(!in || a<=0 || b<=a)return 1;
 Z lo=down((b+1)*S,a+1),hi=up((b+2)*S,a);
 if(!(10*lo>27*S && hi<3*S))return 1;
 L=I((hi+lo)/2,(hi-lo+1)/2);
 std::vector<Z> u;visit(u,P{},P{},unit);
 long total=0;size_t k=0;
 while(true){std::cout<<count[k]<<' ';total+=count[k];if(!count[k])break;++k;}
 std::cout<<"\nfirst_empty "<<k<<" nodes "<<total<<"\n";
}
