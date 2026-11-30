#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <vector>

using Integer = std::int64_t;

bool prime(Integer p) {
    if (p < 2) return false;
    for (Integer j=2; j*j<=p; ++j) if (p%j==0) return false;
    return true;
}
struct Field {
    Integer p;
    Integer add(Integer a, Integer b) const { return a+b>=p ? a+b-p : a+b; }
    Integer sub(Integer a, Integer b) const { return a<b ? a+p-b : a-b; }
    Integer mul(Integer a, Integer b) const { return a*b%p; }
    Integer pow(Integer a, Integer e) const {
        Integer y=1;
        for (;e;e/=2,a=mul(a,a)) if (e%2) y=mul(y,a);
        return y;
    }
};
struct Row {Integer u,v,c;};
struct Pair {int j,k; Row first,second;};
struct Polygon {
    Field f;
    std::vector<Integer> z;
    Polygon(int n,Integer start) {
        f.p=start-start%n+1;
        while (!prime(f.p)) f.p+=n;
        if (f.p>1000000000 || (f.p-1)%n) std::abort();
        z.resize(n);
        for(Integer a=2;a<f.p;a++) {
            Integer g=f.pow(a,(f.p-1)/n),y=1;
            int order=0;
            do {z[order++]=y; y=f.mul(y,g);} while(y!=1 && order<n);
            if(order==n && y==1) return;
        }
        std::abort();
    }
    Row row(int i,int j) const {
        int n=z.size();
        Integer x=z[i],y=z[j],X=z[(n-i)%n],Y=z[(n-j)%n];
        return {f.add(X,Y),f.add(x,y),f.add(f.mul(x,Y),f.mul(y,X))};
    }
    bool excludes(const Row &a,const Row &b,const Row &c,bool common) const {
        Row v{f.sub(b.u,a.u),f.sub(b.v,a.v),f.sub(b.c,a.c)};
        Row w{f.sub(c.u,a.u),f.sub(c.v,a.v),f.sub(c.c,a.c)};
        auto minor=[&](Integer x,Integer y,Integer z,Integer t) {return f.sub(f.mul(x,t),f.mul(y,z));};
        auto d=minor(v.u,v.v,w.u,w.v);
        if(common) return d!=0;
        auto X=minor(v.c,v.v,w.c,w.v), Y=minor(v.u,v.c,w.u,w.c);
        auto h=f.sub(f.add(X,X),f.mul(a.v,d));
        auto g=f.sub(f.mul(a.c,d),f.mul(a.u,X));
        return f.add(f.mul(h,Y),f.mul(g,d))!=0;
    }
};
bool has(const Pair &s,int j){return s.j==j || s.k==j;}
int main(int argc,char**argv) {
    int upto=argc>1?std::atoi(argv[1]):31;
    for(int n=3;n<=upto;n+=2) {
        Polygon first(n,10000000),second(n,20000000);
        std::vector<Pair> pairs;
        for(int d=1;d<=n/2;d++) for(int i=0;i<n;i++){
            int j=(i+d)%n;
            pairs.push_back({i,j,first.row(i,j),second.row(i,j)});
        }
        long long checked=0,secondChecks=0;
        // Rotate a shortest chord of the triple until its unique short arc starts at 0.
        for(int d=1;d<=n/2;d++){
            int start=(d-1)*n;
            auto a=pairs[start];
            for(int i=start+1;i<(int)pairs.size();i++) for(int j=i+1;j<(int)pairs.size();j++){
                const auto &b=pairs[i],&c=pairs[j];
                bool common=(has(b,a.j)&&has(c,a.j))||(has(b,a.k)&&has(c,a.k));
                ++checked;
                if(first.excludes(a.first,b.first,c.first,common)) continue;
                ++secondChecks;
                if(second.excludes(a.second,b.second,c.second,common)) continue;
                std::cerr<<"Unresolved "<<n<<" "<<a.j<<","<<a.k<<" "<<b.j<<","<<b.k<<" "<<c.j<<","<<c.k<<"\n";
                return 1;
            }
        }
        std::cout<<n<<" "<<first.f.p<<" "<<second.f.p<<" "<<checked<<" "<<secondChecks<<std::endl;
    }
}
