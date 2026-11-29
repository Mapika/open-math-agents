#include <array>
#include <cassert>
#include <cstdio>
using S=std::array<int,22>;
bool losing(const S& x){
 int n=0,high=0;
 for(int i=0;i<22;i++){n+=x[i];if(i>=3)high+=x[i];}
 auto [z,o,t]=std::array{x[0],x[1],x[2]};
 if(!high)return true;
 if(high==1){
  if(x[3])return !z;
  if(x[7])return (!o&&!t)||(!(n%2)&&z==1&&o>=2);
  if(x[8])return n%2? !t&&(z==1||o==1):
   ((!t&&(o==1||!z))||(z==1&&o&&t)||(!z&&o==1));
  if(x[9])return n%2? !z&&!t:((!z&&t==1)||(z==1&&!o)||(!z&&!o));
 }
 if(high!=2||n%2)return false;
 if(x[3]&&x[4])return !z&&!o;
 if(x[4]==2)return z==1;
 if(x[4]&&x[5])return z==1&&o>=2&&t;
 if(x[5]==2)return z==1||(!z&&o==1);
 return false;
}
template<class F>bool any(S& x,F good){
 for(int i=3;i<22;++i)if(x[i]){
  x[i]--;
  for(int j=0;j<22;++j)if(x[j]){
   assert(j+2<22);
   x[j]--; x[i-3]++; x[j+2]++;
   bool result=good(x);
   x[j+2]--;x[i-3]--;x[j]++;
   if(result){x[i]++;return true;}
  }
  x[i]++;
 }
 return false;
}
long tested=0,ps=0;
void test(S& x,int high,int exc){
 for(int z=0;z<=8;z++)for(int o=0;o<=8;o++)for(int t=0;t<=8;t++){
  if(z+o+t+high<6||(o+exc)%2==0)continue;
  x[0]=z;x[1]=o;x[2]=t;
  bool p=losing(x);
  bool hasWin=any(x,[](S& y){return !any(y,losing);});
  assert(p!=hasWin);tested++;ps+=p;
 }
}
void shapes(S& x,int val=1,int high=0,int exc=0){
 test(x,high,exc);
 if(high==4)return;
 for(int v=val;v+exc<=13;++v){
  x[v+2]++;shapes(x,v,high+1,exc+v);x[v+2]--;
 }
}
int main(){S x{};shapes(x);std::printf("%ld candidates, %ld P, zero disagreements\n",tested,ps);}
