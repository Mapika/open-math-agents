// Check that every clause is necessary for a Hamiltonian AP cycle.
// Positive clauses must remove all arcs leaving some proper set.
// Negative pairs must violate a degree or a local triple condition.
#include <algorithm>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <sstream>
#include <stdexcept>
#include <string>
#include <vector>

struct Arc { int from, to; };
void require(bool ok, const char* why) { if (!ok) throw std::runtime_error(why); }

bool reaches_all(const std::vector<std::vector<int>>& adj, const std::vector<Arc>& arcs,
                 const std::vector<int>& blocked, int row, int n, bool backwards) {
    std::vector<int> stack{1};
    std::vector<bool> seen(n+1);
    seen[1]=true;
    int count=1;
    while (!stack.empty()) {
        int x=stack.back();
        stack.pop_back();
        for (int id:adj[x]) {
            if (blocked[id]==row) continue;
            int y=backwards ? arcs[id].from : arcs[id].to;
            if (seen[y]) continue;
            seen[y]=true;
            stack.push_back(y);
            ++count;
        }
    }
    return count==n;
}

bool bad_turn(int x, int y, int z) {
    return 2*x!=y+z && 2*y!=x+z && 2*z!=x+y;
}

void audit(int n, const char* path) {
    std::ifstream input(path);
    std::string marker,kind,line;
    int variables,clauses;
    require(bool(input>>marker>>kind>>variables>>clauses),"missing header");
    require(marker=="p" && kind=="cnf" && n>=6 && n<=234 && n%6==0,"invalid header");
    std::vector<Arc> arcs{{0,0}};
    std::vector<std::vector<int>> out(n+1),in(n+1);
    for (int x=1;x<=n;++x) {
        std::vector<int> dest;
        for (int y=1;y<=n;++y) {
            int d=std::abs(x-y);
            if (d && (d&(d-1))==0 && (y-x+3*n)%3==1) dest.push_back(y);
        }
        std::sort(dest.begin(),dest.end(),[x](int a,int b){return std::abs(a-x)<std::abs(b-x);});
        for (int y:dest) {
            int id=arcs.size();
            arcs.push_back({x,y});
            out[x].push_back(id);
            in[y].push_back(id);
        }
    }
    require(int(arcs.size())==variables+1,"variable count");
    std::vector<int> blocked(arcs.size(),-1);
    for (int row=0;row<clauses;++row) {
        int t;
        std::vector<int> c;
        while (input>>t && t!=0) {
            require(t>=-variables && t<=variables,"literal out of range");
            c.push_back(t);
        }
        require(bool(input) && !c.empty(),"empty or missing clause");
        if (c.front()<0) {
            require(c.size()==2 && c[1]<0 && c[0]!=c[1],"unexpected negative clause");
            Arc a=arcs[-c[0]],b=arcs[-c[1]];
            require(a.from==b.from || a.to==b.to ||
                    (a.to==b.from && bad_turn(a.from,a.to,b.to)) ||
                    (b.to==a.from && bad_turn(b.from,b.to,a.to)), "compatible negative pair");
        } else {
            for (int id:c) {
                require(id>0,"mixed clause");
                blocked[id]=row;
            }
            require(!reaches_all(out,arcs,blocked,row,n,false) ||
                    !reaches_all(in,arcs,blocked,row,n,true),"positive clause leaves a strongly connected graph");
        }
    }
    require(!(input>>line),"extra data");
    std::cout<<n<<" "<<variables<<" variables "<<clauses<<" valid necessary clauses\n";
}
int main(int argc,char** argv) {
    if (argc!=3) return 2;
    try { audit(std::stoi(argv[1]),argv[2]); }
    catch (const std::exception& e) { std::cerr<<e.what()<<"\n";return 1; }
}
