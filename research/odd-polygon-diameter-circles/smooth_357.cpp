// Joint three- and five-primary conductor projections.
#include "quinary_seven.cpp"
#include <string>

// Integral witness calculation from the quinary certificate, at p=3 or 5.
bool conductor_shift(const std::vector<Term>& terms,const std::vector<int>& lane,
               const std::vector<Bin>& bins,const Vec& y,int p) {
    Basis basis;
    for(std::size_t i=0;i<terms.size()&&basis.rank<5;++i) {
        const Vec& anchor=terms[bins[lane[i]].first].v;
        Vec v=terms[i].v;
        for(int j=0;j<5;++j) v[j]-=anchor[j];
        basis.add(v);
    }
    int r=basis.rank;
    if(r==5) return false;
    for(int mask=0;mask<32;++mask) {
        std::vector<int> cols;
        for(int j=0;j<5;++j) if(mask&(1<<j)) cols.push_back(j);
        if(int(cols.size())!=r) continue;
        Matrix b{};
        for(int i=0;i<r;++i) for(int j=0;j<r;++j) b[i][j]=basis.original[i][cols[j]];
        long long d=determinant(b,r);
        if(!d) continue;
        long long power=1;
        while((d/power)%p==0) power*=p;
        Wide h{};
        for(int j=0;j<5;++j) h[j]=d*y[j];
        for(int j=0;j<r;++j) {
            Matrix replaced=b;
            for(int i=0;i<r;++i) replaced[i][j]=dot(basis.original[i],y);
            h[cols[j]]-=determinant(replaced,r);
        }
        bool congruent=true;
        int scalar=1;
        while(mod(1LL*scalar*(d/power),p)!=1) ++scalar;  
        for(int j=0;j<5;++j) {
            if(h[j]%power) { congruent=false; break; }
            h[j]=scalar*(h[j]/power);
            if(mod(h[j]-y[j],p)) { congruent=false; break; }
        }
        if(!congruent) continue;
        bool constant=true;
        for(std::size_t i=0;i<terms.size();++i) {
            const Vec& anchor=terms[bins[lane[i]].first].v;
            if(dot(terms[i].v,h)!=dot(anchor,h)) { constant=false; break; }
        }
        if(constant) return true;
    }
    return false;
}

struct Mass {
    int size=0, positive=0, negative=0, largest=0, smallest=0;
    void add(int c) {
        ++size;
        if(c>0) { positive+=c; largest=std::max(largest,c); }
        else { negative-=c; smallest=std::max(smallest,-c); }
    }
    int total() const { return positive-negative; }
    bool can_equal(const Mass& other,int first,int next) const {
        int n=size+other.size, s=total()-other.total();
        int pos=positive+other.negative, neg=negative+other.positive;
        return (n>=first || s==0) && (n>=next || s%first==0)
            && first*std::max(largest,other.smallest)<=pos+(first-1)*neg
            && first*std::max(smallest,other.largest)<=neg+(first-1)*pos;
    }
};
struct Labels { Vec three,five; };
bool read_labels(std::istream& in,Labels& row) {
    for(int& i:row.three) if(!(in>>i)) return false;
    for(int& i:row.five) if(!(in>>i)) return false;
    return true;
}
void save(std::ostream& out,const Labels& row) {
    for(int i:row.three) out<<i<<' ';
    for(int i:row.five) out<<i<<' ';
    out<<'\n';
}

bool exact_test(int a,int b,const std::vector<Mass>& table) {
    int u=a/3,v=b/5;
    for(int i=0;i<a;++i) for(int j=0;j<b;++j)
        if((table[i*b+j].total()+table[(i%u)*b+j%v].total()
            -table[i*b+j%v].total()-table[(i%u)*b+j].total())%7) return false;
    return true;
}

bool higher_groups(int a,int b,int status,const std::vector<Mass>& table,
                   std::vector<int>& group) {
    // A set bit means strictly higher conductor: bit two for 3, bit one for 5.
    if(status==3) {
        const Mass zero{};
        for(int cell=0;cell<a*b;++cell) {
            if(!table[cell].can_equal(zero,3,5)) return false;
            group[cell]=cell;
        }
        return true;
    }
    const bool higher_five=status==1;
    int length=higher_five?3:5;
    int stride=higher_five?(a/3)*b:b/5;
    int rows=higher_five?a/3:a, columns=higher_five?b:b/5;
    int first=higher_five?5:3;
    for(int i=0;i<rows;++i) for(int j=0;j<columns;++j) {
        int anchor=i*b+j, shortest=anchor;
        for(int h=1;h<length;++h)
            if(table[anchor+h*stride].size<table[shortest].size) shortest=anchor+h*stride;
        for(int h=0;h<length;++h) {
            int cell=anchor+h*stride;
            if(cell!=shortest && !table[cell].can_equal(table[shortest],first,7)) return false;
            group[cell]=table[shortest].size?anchor:cell;
        }
    }
    return true;
}

int main(int argc,char** argv) {
    assert(argc==8);
    std::ifstream poly(argv[1]),parents(argv[2]);
    std::string prefix=argv[3];
    int a=std::stoi(argv[4]),b=std::stoi(argv[5]);
    int axis=std::stoi(argv[6]),mask=std::stoi(argv[7]);
    assert(poly && parents && (axis==0 || axis==1 || axis==2));
    assert(3<=a && a<=81 && 5<=b && b<=125 && mask>0 && mask<16);
    std::vector<Term> terms;
    Term term;
    while(poly>>term.v[0]>>term.v[1]>>term.v[2]>>term.v[3]>>term.v[4]>>term.c)
        terms.push_back(term);
    assert(terms.size()==657);
    std::array<std::ofstream,4> out;
    for(int s=0;s<4;++s) if((mask>>s)&1) out[s].open(prefix+"."+std::to_string(s));
    std::array<long long,4> counts{};
    long long examined=0;
    Labels previous;
    std::vector<Mass> table(a*b);
    std::vector<int> y(terms.size()),z(terms.size()),lanes(terms.size()),group(a*b);
    while(read_labels(parents,previous)) {
        int p=axis==2?3:5, step=(axis==2?a:b)/p;
        const Vec& origin=axis==2?previous.three:previous.five;
        int pivot=0;
        while(pivot<5 && origin[pivot]%p==0) ++pivot;
        assert(pivot<5 && origin[pivot]==1);
        for(std::size_t k=0;k<terms.size();++k) {
            if(axis!=2) y[k]=mod(dot(terms[k].v,previous.three),a);
            if(axis!=1) z[k]=mod(dot(terms[k].v,previous.five),b);
        }
        for(int code=0;code<(axis==0?1:p*p*p*p);++code) {
            Labels row=previous;
            Vec& lifted=axis==2?row.three:row.five;
            int digits=code;
            if(axis) for(int j=0;j<5;++j) if(j!=pivot) {
                lifted[j]+=(digits%p)*step; digits/=p;
            }
            ++examined;
            std::fill(table.begin(),table.end(),Mass{});
            for(std::size_t k=0;k<terms.size();++k) {
                if(axis==2) y[k]=mod(dot(terms[k].v,row.three),a);
                if(axis==1) z[k]=mod(dot(terms[k].v,row.five),b);
                table[y[k]*b+z[k]].add(terms[k].c);
            }
            for(int s=0;s<4;++s) if((mask>>s)&1) {
                if(s==0) {
                    if(!exact_test(a,b,table)) continue;
                } else {
                    if(!higher_groups(a,b,s,table,group)) continue;
                    std::vector<Bin> anchors(a*b);
                    for(std::size_t k=0;k<terms.size();++k) {
                        lanes[k]=group[y[k]*b+z[k]];
                        if(anchors[lanes[k]].first<0) anchors[lanes[k]].first=int(k);
                    }
                    if((s&2) && conductor_shift(terms,lanes,anchors,row.three,3)) continue;
                    if((s&1) && conductor_shift(terms,lanes,anchors,row.five,5)) continue;
                }
                ++counts[s]; save(out[s],row);
            }
        }
    }
    std::cout<<examined;
    for(long long c:counts) std::cout<<' '<<c;
    std::cout<<'\n';
}
