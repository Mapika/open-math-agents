#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <queue>
#include <vector>
using namespace std;

struct Cell { array<int,3> q; int cost,wall; vector<int> adj; };
struct Census {
  int n,d,root;
  vector<Cell> cells;
  vector<unsigned char> used;
  vector<uint64_t> counts;
  vector<array<int,3>> need;
  int id(int a,int b,int c) const { return a*(a+1)*(a+2)/6+b*(b+1)/2+c; }
  Census(int n):n(n),d(n/6),counts(n+1) {
    for (int a=0;a<=d;a++)for(int b=0;b<=a;b++)for(int c=0;c<=b;c++) {
      array<int,3> q{a,b,c}; int zero=(a==0)+(b==0)+(c==0);
      int perm=(a==c)?1:((a==b||b==c)?3:6);
      cells.push_back({q,perm*(1<<(3-zero)),(a==b)+2*(b==c)+4*(c==0),{}});
    }
    for(auto& cell:cells) for(int k=0;k<3;k++)for(int s:{-1,1}) {
      auto q=cell.q;q[k]+=s;
      if(q[0]>d||q[2]<0||q[0]<q[1]||q[1]<q[2])continue;
      cell.adj.push_back(id(q[0],q[1],q[2]));
    }
    used.resize(cells.size());need.resize(cells.size());
  }
  void distances(int layer) {
    for(int w=0;w<3;w++) {
      using D=pair<int,int>; priority_queue<D,vector<D>,greater<D>> Q;
      for(int i=layer;i<int(cells.size());i++) {
        if(cells[i].wall&(1<<w)){need[i][w]=0;Q.emplace(0,i);}
        else need[i][w]=n+1;
      }
      while(!Q.empty()) {
        auto [d,i]=Q.top();Q.pop();if(d!=need[i][w])continue;
        for(int j:cells[i].adj)if(j>=layer && d+cells[i].cost<need[j][w]) {
          need[j][w]=d+cells[i].cost;Q.emplace(need[j][w],j);
        }
      }
    }
  }
  void extend(int mass,int walls, array<int,3> left,vector<int>& boundary,int start) {
    if(walls==7){if(counts[mass]==UINT64_MAX)abort();counts[mass]++;}
    if(mass+*max_element(left.begin(),left.end())>n)return;
    int stop=boundary.size();
    for(int z=start;z<stop;z++) {
      int v=boundary[z]; auto const& V=cells[v];
      if(mass+V.cost>n)continue;
      for(int j:V.adj) if(j>root && !used[j]) {used[j]=1;boundary.push_back(j);}
      auto next=left;
      for(int w=0;w<3;w++)next[w]=min(next[w],need[v][w]);
      extend(mass+V.cost,walls|V.wall,next,boundary,z+1);
      for(int t=stop;t<int(boundary.size());t++)used[boundary[t]]=0;
      boundary.resize(stop);
    }
  }
  void run() {
    for(root=0;root<int(cells.size());root++) {
      auto const& V=cells[root];if(V.q[1]==0&&V.q[2]==0)distances(root);
      if(V.cost+*max_element(need[root].begin(),need[root].end())>n)continue;
      vector<int> boundary;
      for(int j:V.adj) if(j>root) {used[j]=1;boundary.push_back(j);}
      extend(V.cost,V.wall,need[root],boundary,0);
      for(int j:boundary)used[j]=0;
    }
    for(int i=1;i<=n;i++)cout<<i<<" "<<counts[i]<<"\n";
  }
};
int main(int argc,char** argv){assert(argc==2); Census(atoi(argv[1])).run();}
