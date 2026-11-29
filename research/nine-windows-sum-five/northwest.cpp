/*
 * Independent enumeration of Hardin's A146126 for board sizes 4 through 20.
 * The northwest k by k block has five occupied cells, with k = n - 2.
 * Every singleton component in this block must meet its south or east edge
 * to have a chance of receiving an occupied neighbour on the full board.
 * Enumerate the ordinary connected components in decreasing order of size
 * and increasing order of placement index for equal sizes.
 *
 * Each of the two east columns copies the count of its matching west
 * column. Each of the two south rows copies the count of its north row.
 * The four southeast entries are then forced by the mixed differences
 * of the window sums. Every completed row is tested for equal neighbours.
 */
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <limits>
#include <set>
#include <vector>
using namespace std;
using Shape=vector<pair<int,int>>;
using Placement=array<pair<int,int>,5>;
constexpr array<int,4> dx{-1,0,0,1},dy{0,-1,1,0};
Shape normalize(Shape s) {
 int a=s.front().first,b=s.front().second;
 for(auto [x,y]:s){a=min(a,x);b=min(b,y);}
 for(auto &[x,y]:s){x-=a;y-=b;}
 sort(s.begin(),s.end());return s;
}
struct Boards {
 int n,k,all,km; array<int,24> core{},rows{};
 array<vector<int>,6> slots; array<vector<Placement>,6> parts;
 uint64_t count=0;
 explicit Boards(int side):n(side),k(n-2),all((1<<n)-1),km((1<<k)-1){
  for(int v=0;v<=km;++v)if(popcount((unsigned)v)<=5)slots[popcount((unsigned)v)].push_back(v);
  set<Shape> shapes{{{0,0}}};
  for(int t=1;t<=5;++t){
   set<Shape> extended;
   for(auto const&s:shapes){
    int h=0,w=0; for(auto [x,y]:s){h=max(h,x+1);w=max(w,y+1);}
    for(int a=0;a+h<=k;++a)for(int b=0;b+w<=k;++b){
     if(t==1 && a!=k-1 && b!=k-1)continue;
     Placement p{};int i=0;for(auto [x,y]:s)p[i++]={a+x,b+y};
     parts[t].push_back(p);
    }
    if(t<5)for(auto [x,y]:s)for(int i=0;i<4;++i){
     pair<int,int> z{x+dx[i],y+dy[i]};
     if(find(s.begin(),s.end(),z)==s.end()){
      auto e=s;e.push_back(z);extended.insert(normalize(e));
     }
    }
   }
   shapes=move(extended);
  }
 }
 bool ok(int i)const{
  int v=rows[i];
  int yes=(~(v^(v<<1))&(all-1))|(~(v^(v>>1))&(all>>1));
  if(i)yes|=~(v^rows[i-1]);
  if(i+1<n)yes|=~(v^rows[i+1]);
  return (yes&all)==all;
 }
 void south(int i){
  if(i==2){if(ok(n-1)){assert(count<numeric_limits<uint64_t>::max());++count;}return;}
  const int src=core[i];
  for(int mask:slots[popcount((unsigned)src)]){
   int u=mask;
   bool binary=true;
   for(int j=0;j<2;++j){
    int x=((mask>>j)&1)+((rows[i]>>(k+j))&1)-((src>>j)&1);
    if(x<0 || x>1){binary=false;break;}
    u|=x<<(k+j);
   }
   if(binary){rows[k+i]=u;if(ok(k+i-1))south(i+1);}
  }
 }
 void east(int j){
  if(j==2){for(int i=0;i+1<k;++i)if(!ok(i))return;south(0);return;}
  int num=0;for(int i=0;i<k;++i)num+=(core[i]>>j)&1;
  int b=1<<(k+j);
  for(int v:slots[num]){
   for(int i=0;i<k;++i)rows[i]=(rows[i]&~b)|(((v>>i)&1)*b);
   east(j+1);
  }
 }
 void choose(int rem,int bound,int start){
  if(!rem){rows=core;east(0);return;}
  for(int t=min(rem,bound);t>=1;--t)for(int i=(t==bound?start:0);i<(int)parts[t].size();++i){
   auto const&p=parts[t][i];bool separate=true;
   for(int j=0;j<t;++j){
    auto[x,y]=p[j];int local=(core[x]|(core[x]<<1)|(core[x]>>1)|core[x+1]|(x?core[x-1]:0));
    if((local>>y)&1){separate=false;break;}
   }
   if(!separate)continue;
   for(int j=0;j<t;++j){auto[x,y]=p[j];core[x]|=1<<y;}
   choose(rem-t,t,i+1);
   for(int j=0;j<t;++j){auto[x,y]=p[j];core[x]^=1<<y;}
  }
 }
};
int main(int argc,char**argv){for(int i=1;i<argc;++i){
 int n=atoi(argv[i]); if(n<4 || n>20){std::fprintf(stderr,"Supported board sizes range from 4 through 20.\n");return 2;}
 Boards b(n);b.choose(5,5,0);printf("%d %llu\n",n,(unsigned long long)b.count);fflush(stdout);
}}
