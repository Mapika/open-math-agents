// Project the quinary coordinate, keeping an exact ternary coordinate.
#include "quinary_seven.cpp"

struct Mass {
    int size = 0, positive = 0, negative = 0, largest = 0, smallest = 0;
    void add(int c) {
        ++size;
        if (c>0) { positive+=c; largest=std::max(largest,c); }
        else { negative-=c; smallest=std::max(smallest,-c); }
    }
    int total() const { return positive-negative; }
    bool can_equal(const Mass& other) const {
        int n=size+other.size, s=total()-other.total();
        int pos=positive+other.negative, neg=negative+other.positive;
        return (n>=5 || s==0) && (n>=7 || s%5==0)
            && 5*std::max(largest,other.smallest)<=pos+4*neg
            && 5*std::max(smallest,other.largest)<=neg+4*pos;
    }
};

int main(int argc,char** argv) {
    assert(argc==6);
    int q=std::stoi(argv[1]), step=q/5;
    assert(q==5 || q==25 || q==125);
    std::ifstream source(argv[2]),parents(argv[3]);
    std::ofstream higher(argv[4]),exact(argv[5]);
    assert(source && parents && higher && exact);
    std::vector<Term> terms;
    Term term;
    while(source>>term.v[0]>>term.v[1]>>term.v[2]>>term.v[3]>>term.v[4]>>term.c)
        terms.push_back(term);
    assert(terms.size()==657);
    Vec y,z;
    long long examined=0,terminal=0,retained=0;
    while(parents>>y[0]>>y[1]>>y[2]>>y[3]>>y[4]
                 >>z[0]>>z[1]>>z[2]>>z[3]>>z[4]) {
        Vec lift=z;
        int pivot=0;
        while(pivot<5 && z[pivot]%5==0) ++pivot;
        assert(pivot<5 && z[pivot]==1);
        std::vector<int> cubic;
        for(const Term& t:terms) cubic.push_back(mod(dot(t.v,y),3));
        for(int code=0;code<(q==5?1:625);++code) {
            int digits=code;
            for(int j=0;j<5;++j) if(j!=pivot) {
                lift[j]=z[j]+(digits%5)*step; digits/=5;
            }
            std::vector<std::array<Mass,3>> bins(q);
            std::vector<int> lanes(terms.size());
            for(std::size_t i=0;i<terms.size();++i) {
                lanes[i]=mod(dot(terms[i].v,lift),q);
                bins[lanes[i]][cubic[i]].add(terms[i].c);
            }
            bool can_end=true,can_continue=true;
            for(int j=0;j<q && (can_end || can_continue);++j) {
                const auto& b=bins[j];
                const auto& anchor=bins[j%step];
                for(int i=1;i<3;++i)
                    if((b[i].total()-b[0].total()-anchor[i].total()+anchor[0].total())%7)
                        can_end=false;
                int a=0;
                for(int i=1;i<3;++i) if(b[i].size<b[a].size) a=i;
                for(int i=0;i<3;++i) if(i!=a && !b[i].can_equal(b[a])) can_continue=false;
            }
            auto emit=[&](std::ostream& out) {
                for(int j:y) out<<j<<' ';
                for(int j:lift) out<<j<<' ';
                out<<'\n';
            };
            if(can_end) { emit(exact); ++terminal; }
            if(can_continue) {
                std::vector<Bin> groups(3*q);
                for(std::size_t i=0;i<terms.size();++i) {
                    int j=lanes[i];
                    const auto& b=bins[j];
                    bool empty=!b[0].size || !b[1].size || !b[2].size;
                    lanes[i]=3*j+(empty?cubic[i]:0);
                    if(groups[lanes[i]].first<0) groups[lanes[i]].first=int(i);
                }
                if(!has_shift(terms,lanes,groups,lift)) { emit(higher); ++retained; }
            }
            ++examined;
        }
    }
    std::cout<<examined<<' '<<terminal<<' '<<retained<<'\n';
}
