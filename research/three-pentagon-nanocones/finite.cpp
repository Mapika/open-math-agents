// Independent direct counts for the finite-coefficient identity certificate.
#include <algorithm>
#include <cassert>
#include <cmath>
#include <cstdlib>
#include <iostream>
#include <vector>
using I=long long;
bool five(int a,int b,int c,int d,int e) {
    return std::min({a,b,c,d,e})>=0 && a<=c+d && b<=d+e && c<=e+a && d<=a+b && e<=b+c;
}
I four(int a,int b,int c,int d){
    if ((!a&&!b)||(!b&&!c)||(!c&&!d)||(!d&&!a))return 0;
    if(!a||!c)return four(b,c,d,a);
    I ret=0;
    while (a>0&&c>0){
        // first-row branch has z=(a-1-y,b,z2,z3,delta+y)
        int z2=c-(!d), z3=std::max(0,d-1), delta=bool(d);
        if(a-1+delta>=z2 && z2>=0){
            int lo=std::max({int(!d),a-1-z2-z3,b-z3-delta});
            int hi=std::min({a-1,a-1+b-z3,b+z2-delta});
            ret+=std::max(0,hi-lo+1);
        }
        if(b)ret+=five(0,b-1,z2,z3,a-(!d));
        else if(!d&&a==c)++ret;
        int gone=(!b)+(!d);
        a+=1-gone;c-=gone;b=std::max(0,b-1);d=std::max(0,d-1);
    }
    return ret;
}
I reflected(int n,int e){
 I r=0;
 for(int s=n,t=n+e;t>0;++s,--t){
    if(s%2==0){int w=s/2;r+=2*std::min(w,t-1);r+=(t<=w);}
    for(int y=0;2*y<s;++y)r+=five(y,s-2*y-1,y,t-1,t-1);
 }
 return r;
}
int main(){
 for(int e=0;e<=1;++e){
    I last=0,oldref=0;
    // Multiply each specified numerator by geometric factors for 1/B.
    const std::vector<int> numerator=e?std::vector<int>{0,1,5,7,5}:std::vector<int>{0,1,4,4,4,3,2};
    std::vector<I> refseries(161);
    for(int i=0;i<int(numerator.size());++i)refseries[i]=numerator[i];
    // 1/[(1-t)^2(1+t)^2(1+t+t^2)] = (1-t)/[(1-t^2)^2(1-t^3)].
    for(int i=160;i>0;--i)refseries[i]-=refseries[i-1];
    for(int k:{2,2,3})for(int i=k;i<=160;++i)refseries[i]+=refseries[i-k];
    for(int n=1;n<=160;++n){
     I cnt=0;
     for(int s=n,t=n+e;t>0;++s,--t){
        for(int x=0;x<s;++x)cnt+=four(s-1-x,t,t-1,1+x);
        cnt+=four(0,t-1,t-1,s);
     }
     I target=(2LL*n*(n+e)*(n+e)+1)/3;
     if(cnt-last!=target){std::cerr<<e<<' '<<n<<' '<<cnt-last<<' '<<target<<'\n';return 1;}
     I r=reflected(n,e);
     if(r-oldref!=refseries[n])return 2;
     oldref=r;last=cnt;
    }
    std::cout<<"mode "<<e<<" agrees through 160"<<'\n';
 }
}
