#include <cstdio>
#include <cstdlib>
#include <cmath>
#include <algorithm>
#include <cstdint>
using namespace std;
struct P {double b,mu,sd;};
static const int M=6852224;
P at(double u,int eta){
 double r=exp(u),q=exp(-u),sum=0,a=0,b=0;
 for(int e:{2,4,22,1130}){double v=exp(e*u);sum+=v;a+=e*v;b+=e*e*v;}
 double B=5+eta*(r-q)-sum,mu=(a-eta*(r+q))/B;
 return {B,mu,sqrt(mu*mu+(b-eta*(r-q))/B)};
}
double inv(double m,int eta){
 double l=eta==1?-1.60:-.2,h=.000608;
 for(int i=0;i<38;i++){double u=(l+h)/2; P p=at(u,eta);
  if(p.b<=0 || p.mu>m) h=u;else l=u;}
 return (l+h)/2;
}
int main(int argc,char**argv){
 int first=atoi(argv[1]),last=atoi(argv[2]);
 for(int k=first;k<=last;k++) for(int s=0;s<M;){
  double sig=at(inv(double(s)/k,1),1).sd*sqrt(k);
  int mid=min(M-1,s+int(1.7*sig));
  double u=inv(double(mid)/k,1);u=round(u*1e12)*1e-12;
  double hsig=at(u,1).sd*sqrt(k);
  int j=min(M-1,max(s+1,mid+int(1.7*hsig)));
  double b0=min(at(u,1).b,at(u,-1).b);
  int N=64;long long il=0,ir=0;
  while(N<(j-s+1))N*=2;
  for(;;N*=2){
    double bestl=1e40,bestr=1e40;
    for(int dir:{-1,1}){
     double target=double((dir<0?j-N:s+N))/k;
     for(int eta:{-1,1}){
      double v=inv(target,eta);
      for(double w:{v,max(v,0.), min(v,0.),(v+u)/2.}){
       if(dir*(w-u)<=0)continue;
       long long p=llround(w*1e12);w=p*1e-12;
       double b=min(at(w,1).b,at(w,-1).b);
       if(b<=0)continue;
       double e=k*log(b0/b)-(w-u)*(dir<0?j-N:s+N)-log(-expm1(-abs(w-u)*N))+log(150.);
       if(dir<0&&e<bestl){bestl=e;il=p;}if(dir>0&&e<bestr){bestr=e;ir=p;}
      }
     }
    }
    if(bestl<-53&&bestr<-53)break;
    if(N>=1<<29){fprintf(stderr,"failed %d %d %d %g\n",k,s,j,u);return 1;}
  }
  printf("%d %d %d %lld %d %lld %lld\n",k,s,j,llround(u*1e12),N,il,ir);
  s=j+1;
 }
}
