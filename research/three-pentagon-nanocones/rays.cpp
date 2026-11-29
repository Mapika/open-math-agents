// Exact integer extreme rays of all supplied nonnegative homogenized cones in R^6.
#include <array>
#include <numeric>
#include <algorithm>
#include <iostream>
#include <vector>
#include <set>
using I=long long;
using Row=std::array<I,6>;
I det(std::array<std::array<I,5>,5> a) {
    I last=1,sign=1;
    for (int k=0;k<4;++k) {
        int p=k;while (p<5 && !a[p][k]) ++p;
        if (p==5) return 0;
        if(p!=k){std::swap(a[k],a[p]);sign=-sign;}
        for(int i=k+1;i<5;++i)for(int j=k+1;j<5;++j)
            a[i][j]=(a[k][k]*a[i][j]-a[i][k]*a[k][j])/last;
        last=a[k][k];
    }
    return sign*a[4][4];
}
int main(){
  int m;std::set<I> degrees;I top=0;
  while(std::cin>>m){
    std::vector<Row> H(m+1);
    for(int i=0;i<m;++i)for(auto &k:H[i])std::cin>>k;
    H[m++]={0,0,0,0,0,1};
    for(int a=0;a<m;++a)for(int b=a+1;b<m;++b)for(int c=b+1;c<m;++c)
    for(int d=c+1;d<m;++d)for(int e=d+1;e<m;++e){
        std::array<int,5> sel={a,b,c,d,e};Row v;
        for(int missing=0;missing<6;++missing){
            std::array<std::array<I,5>,5> minor;
            for(int k=0;k<5;++k)for(int j=0;j<5;++j)
                minor[k][j]=H[sel[k]][j+(j>=missing)];
            v[missing]=det(minor)*(missing%2?-1:1);
        }
        I g=0;for(I k:v)g=std::gcd(g,k);
        if(!g)continue;
        bool neg=false,pos=false;
        for(auto &row:H){
          I p=std::inner_product(row.begin(),row.end(),v.begin(),I(0));
          neg|=p<0;pos|=p>0;if(neg&&pos)break;
        }
        if(neg&&pos)continue;
        for(auto &k:v)k/=neg?-g:g;
        if(v.back())top=std::max(top,(v[0]+v.back()-1)/v.back());
        else{if(v[0]<=0)return 1;degrees.insert(v[0]);}
    }
  }
  std::cout<<"vertex ceil bound "<<top<<", recession weights";
  for(I d:degrees)std::cout<<' '<<d;std::cout<<'\n';
}
