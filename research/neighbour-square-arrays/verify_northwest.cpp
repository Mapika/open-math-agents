#include <vector>
#include <array>
#include <bit>
#include <cstdint>
#include <stdexcept>
#include <cstdio>
#include <algorithm>
using namespace std;
struct Solver{
 int n,k,all,kMask; uint64_t count=0;
 vector<int> rows;
 vector<vector<int>> slots;
 static int checked_size(int n) {
  if(n<6 || n>17) throw invalid_argument("supported boards have side 6 through 17");
  return n;
 }
 explicit Solver(int side):n(checked_size(side)),k(n-3),all((1<<n)-1),kMask((1<<k)-1),
     rows(n,0),slots(k+1){
   for(int m=0;m<=kMask;++m)slots[popcount((unsigned)m)].push_back(m);
 }
 bool ok(int i) const {
  int v=rows[i];
  int equal=((~(v^(v<<1))) & (all^1))|((~(v^(v>>1))) & (all>>1));
  if(i>0)equal|=~(v^rows[i-1]);
  if(i+1<n)equal|=~(v^rows[i+1]);
  return (equal&all)==all;
 }
 void bottom(int i){
  if(i==3){if(ok(n-2)&&ok(n-1))++count;return;}
  int top=rows[i]&kMask;
  for(int v:slots[popcount((unsigned)top)]){
   int u=v;
   bool valid=true;
   for(int j=0;j<3;++j){
    int x=((v>>j)&1)+((rows[i]>>(k+j))&1)-((top>>j)&1);
    if(x<0||x>1){valid=false;break;}
    u|=x<<(k+j);
   }
   if(valid){
    rows[k+i]=u;
    if(ok(k+i-1))bottom(i+1);
   }
  }
 }
 void east(int j){
  if(j==3){
   for(int i=0;i<k-1;++i)if(!ok(i))return;
   bottom(0);return;
  }
  int num=0;
  for(int i=0;i<k;++i)num+=(rows[i]>>j)&1;
  int b=1<<(k+j);
  for(int v:slots[num]){
    for(int i=0;i<k;++i)rows[i]=(rows[i]&~b)|(((v>>i)&1)*b);
    east(j+1);
  }
 }
 void four(int a,int left){
  if(left==0){
   for(int i=0;i+1<k;++i){
    int v=rows[i]&kMask;
    int near=(v<<1)|(v>>1)|rows[i+1]|(i ? rows[i-1] : 0);
    if(v&~near&(kMask>>1))return;
   }
   east(0);
   return;
  }
  for(int i=a;i<=k*k-left;++i){
   int &r=rows[i/k];int b=1<<(i%k);
   r|=b;four(i+1,left-1);r&=~b;
  }
 }
};
int main(){for(int n=6;n<=17;++n){Solver s(n);s.four(0,4);printf("%d %llu\n",n,(unsigned long long)s.count);fflush(stdout);}}
