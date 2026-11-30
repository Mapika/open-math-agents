// Finite verification for the six-chord diameter-circle residual at base 13.
#include <algorithm>
#include <array>
#include <cassert>
#include <iostream>
#include <map>
#include <vector>

using Row = std::array<int,6>;
using Matrix = std::vector<Row>;
constexpr int p = 13, square = p*p, precision = square*square;

int mod(long long a, int m) {
    int r = a % m;
    return r < 0 ? r + m : r;
}

Row read_row() {
    Row row{};
    for (int& entry : row) std::cin >> entry;
    assert(std::cin);
    return row;
}

int dot(const Row& a, const Row& b) {
    int result = 0;
    for (int j=0; j<6; ++j) result += a[j]*b[j];
    return result;
}

int inverse(int a, int m) {
    int b=m, u=1, v=0;
    while (b) {
        int q=a/b;
        a-=q*b; std::swap(a,b);
        u-=q*v; std::swap(u,v);
    }
    assert(a==1);
    return mod(u,m);
}

struct Index { int rank, exponent, valuation; };

// Smith valuations through 13^4. Unit pivots can be cleared by invertible
// operations. If there is no unit left, dividing the remaining submatrix
// by 13 adds one to each of its remaining elementary-divisor valuations.
Index index(Matrix a) {
    int rank=0, modulus=precision, level=0, sum=0, largest=0;
    while (rank<5 && rank<static_cast<int>(a.size()) && modulus>1) {
        int row=-1,col=-1;
        for (int i=rank; i<static_cast<int>(a.size()) && row<0; ++i) {
            for (int j=rank;j<5;++j) if (a[i][j]%p) {row=i; col=j; break;}
        }
        if (row<0) {
            for (int i=rank; i<static_cast<int>(a.size()); ++i)
                for (int j=rank; j<5; ++j) a[i][j]/=p;
            modulus/=p;
            ++level;
            continue;
        }
        std::swap(a[rank],a[row]);
        for (Row& v : a) std::swap(v[rank],v[col]);
        int unit = inverse(mod(a[rank][rank],modulus),modulus);
        for (int j=rank+1; j<5; ++j)
            a[rank][j]=mod(1LL*a[rank][j]*unit,modulus);
        for (int i=rank+1; i<static_cast<int>(a.size()); ++i) {
            int factor=a[i][rank];
            for (int j=rank+1; j<5; ++j)
                a[i][j]=mod(a[i][j]-1LL*factor*a[rank][j],modulus);
        }
        ++rank;
        largest=level;
        sum+=level;
    }
    return {rank,largest,sum};
}

struct Term { Row exponent; int coefficient, digit; };
using Groups = std::array<std::vector<Term>,p>;

bool projected_zero(const Groups& groups, const Row& z) {
    for (const auto& group : groups) {
        std::array<int,p> sums{};
        for (const Term& t : group)
            sums[mod(t.digit+dot(t.exponent,z),p)] += t.coefficient;
        for (int c : sums) if (c%p) return false;
    }
    return true;
}

bool repeated_or_common(const Row& y) {
    for (int i=0;i<6;i+=2)
        for (int j=i+2;j<6;j+=2)
            if (std::minmax(y[i],y[i+1])==std::minmax(y[j],y[j+1]))
                return true;
    for (int t : y)
        if ((y[0]==t || y[1]==t) && (y[2]==t || y[3]==t) && (y[4]==t || y[5]==t))
            return true;
    return false;
}

std::array<int,4> verify_lattice(const Matrix& eligible, const Row& y) {
    Matrix lattice;
    for (const Row& row : eligible)
        if (dot(row,y)%square==0) lattice.push_back(row);
    Index base=index(lattice);
    assert(base.exponent<=1);
    int max_content=0, failures=0;
    for (int j=0; j<6; ++j) for (int k=j+1; k<6; ++k) {
        Row comparison{};
        comparison[j]=1;
        comparison[k]=-1;
        lattice.push_back(comparison);
        Index augmented=index(lattice);
        lattice.pop_back();
        if (augmented.rank==base.rank) continue;
        assert(augmented.rank==base.rank+1);
        int content=augmented.valuation-base.valuation;
        assert(content==0 || content==1);
        max_content=std::max(max_content,content);
        failures += content==0 ? 1 : p;
    }
    // Denominator 13^2: this is the union bound for all outside comparisons.
    assert(failures<square);
    return {base.rank,base.exponent,base.valuation,max_content};
}

int main() {
    std::vector<Term> terms;
    for (int j=0; j<657; ++j) {
        Row row=read_row();
        int c;
        std::cin>>c;
        terms.push_back({row,c,0});
    }
    Matrix rows;
    for (int j=0; j<6557; ++j) rows.push_back(read_row());
    std::map<std::array<int,4>,int> census;
    int assignments=0, survivors=0;
    for (int d=0; d<82; ++d) {
        Row x=read_row();
        int anchor=0;
        while (anchor<6 && x[anchor]==0) ++anchor;
        assert(anchor<5 && x[anchor]==1 && x[5]==0);
        Matrix eligible;
        for (const Row& row : rows) if (dot(row,x)%p==0) eligible.push_back(row);
        Groups groups;
        for (Term t : terms) {
            int residue=mod(dot(t.exponent,x),square);
            t.digit=residue/p;
            groups[residue%p].push_back(t);
        }
        // Every group must pass; testing the smaller ones first is cheaper.
        std::sort(groups.begin(),groups.end(),[](const auto& a,const auto& b){return a.size()<b.size();});
        for (int code=0; code<square*square; ++code) {
            ++assignments;
            int digits=code;
            Row z{};
            for (int j=0;j<5;++j) if (j!=anchor) {z[j]=digits%p; digits/=p;}
            if (!projected_zero(groups,z)) continue;
            ++survivors;
            Row y;
            for (int j=0; j<6; ++j) y[j]=x[j]+p*z[j];
            assert(repeated_or_common(y));
            ++census[verify_lattice(eligible,y)];
        }
    }
    std::cout<<"rank exponent index content count\n";
    for (const auto& kv : census) {
        for (int entry : kv.first) std::cout<<entry<<" ";
        std::cout<<kv.second<<"\n";
    }
    std::cout<<assignments<<" assignments, "<<survivors<<" survivors\n";
    assert(assignments==2342002 && survivors==19234);
}
