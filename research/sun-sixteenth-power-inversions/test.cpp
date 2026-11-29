#include <iostream>
#include <vector>
int main() {
 constexpr int limit=65000;
 std::vector<bool> composite(limit+1);
 for(int p=2;p*p<=limit;p++) if(!composite[p])
   for(int x=p*p;x<=limit;x+=p) composite[x]=true;
 int verified=0;
 for(int p=3;p<=limit;p+=2) {
   if(composite[p] || p%8==7) continue;
   std::vector<unsigned char> bit(p+1),square(p);
   int parity=0;
   for(int j=1;2*j<p;j++) {
     long long x=j;
     for(int k=0;k<4;k++){ x=x*x%p; if(k==0) square[x]=1; }
     int small=0;
     for(int t=x;t;t-=t&-t) small^=bit[t];
     parity ^= ((j-1)&1)^small;
     for(int t=x;t<=p;t+=t&-t) bit[t]^=1;
   }
   int e=0;
   if(p%16==9) for(int i=1;4*i<p;i++) e^=square[i];
   if(p%8==3 || p%8==5) e=(p-3)/8%2;
   if(e!=parity){std::cerr<<"Mismatch at "<<p<<std::endl;return 1;}
   ++verified;
 }
 std::cout<<"Verified "<<verified<<" primes through "<<limit<<std::endl;
}
