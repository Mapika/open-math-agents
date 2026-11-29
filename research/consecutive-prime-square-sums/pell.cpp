#include <gmpxx.h>
#include <iostream>
#include <cmath>
#include <cstdlib>
#include <algorithm>
int main(int argc,char**argv) {
 int bits=std::atoi(argv[1]), D=std::atoi(argv[2]), minBits=argc>3?std::atoi(argv[3]):0; long checked=0,twin=0;
 for(int s=0;s*s<=4*D;++s) for(int t=std::max(1,(3*s+1)/2);t*t-2*s*s<=D;++t){
   int d=t*t-2*s*s;if(d<=0)continue;
   mpz_class a=s,b=t;
   while(mpz_sizeinbase(a.get_mpz_t(),2)*2<=bits){
     mpz_class c=2*a*a;
     if(c>=4 && mpz_sizeinbase(c.get_mpz_t(),2)>=minBits && d<=8*mpz_sizeinbase(c.get_mpz_t(),2)){
       ++checked;
       mpz_class q,p,r,u;
       mpz_nextprime(q.get_mpz_t(),c.get_mpz_t());
       if(q-c<2*d && q>2){
         p=2*c-q;
         if(p>1 && mpz_probab_prime_p(p.get_mpz_t(),15)){
           mpz_class z;mpz_nextprime(z.get_mpz_t(),p.get_mpz_t());
           if(z==q){
             ++twin;mpz_nextprime(r.get_mpz_t(),q.get_mpz_t());
             u=2*c+4*d-r;
             if(u>r && mpz_probab_prime_p(u.get_mpz_t(),15)){
               mpz_nextprime(z.get_mpz_t(),r.get_mpz_t());if(z==u)std::cout<<"HIT "<<p<<" "<<q<<" "<<r<<" "<<u<<" "<<a<<" "<<b<<std::endl;
             }
           }
         }
       }
     }
     mpz_class v=3*a+2*b;b=4*a+3*b;a=v;
   }
 }
 std::cout<<"Checked "<<checked<<" centered "<<twin<<std::endl;
}
