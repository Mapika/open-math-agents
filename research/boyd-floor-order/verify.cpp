// Integer dot products with Q96 coefficients. Input is made by constants.py.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <string>
#include <vector>
using Int=__int128_t;
using Uns=__uint128_t;
constexpr Int one=Int(1)<<96;
constexpr int width=1131, M=6852224;
Int read_int(std::ifstream &in){
    std::string s;in>>s;assert(!s.empty());
    Int x=0;
    for(char c:s) if(c!='-'){assert(c>='0' && c<='9');x=x*10+c-'0';}
    return s[0]=='-'?-x:x;
}
Int product(Int a,Int b){
    // Inputs have magnitude <= 6*2^96 and <= 2^96 respectively.
    Uns x=a<0?-a:a,y=b<0?-b:b;
    uint64_t x0=x,y0=y,x1=x>>64,y1=y>>64;
    Uns lo=Uns(x0)*y0;
    Uns mid=Uns(x1)*y0+Uns(x0)*y1+(lo>>64);
    Uns top=Uns(x1)*y1+(mid>>64);
    Int out=(top<<32)+(uint64_t(mid)>>32);
    return (a<0)!=(b<0)?-out:out;
}
int main(){
    std::ifstream in("q96.txt");
    Int q=read_int(in),rinv=read_int(in);
    assert(5*one<q && q<6*one && 0<rinv && rinv<one);
    std::array<Int,width> v;
    for(auto &x:v){x=read_int(in);assert(-one<=x && x<=one);}
    std::vector<std::pair<int,Int>> weights;
    for(int j=1;j<width;j++) {
        auto x=read_int(in);assert(-one<=x && x<=one);
        if(x)weights.emplace_back(j,x);
    }
    std::string extra;assert(!(in>>extra));
    for(int n=width;n<M;n++){
        Int x=0;
        for(auto [j,b]:weights)x+=product(b,v[(n-j)%width]);
        assert(-one<=x && x<=one);
        Int score=product(q,v[(n-1)%width])-product(rinv,x);
        if(n>=10000 && n<M-1)assert(score>(one>>51));
        if(n==M-1)assert(score<-(one>>38));
        v[n%width]=x;
    }
    std::cout<<"Verified all scaled signs through the correction at 6852224.\n";
}
