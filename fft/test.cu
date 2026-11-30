#include "../gap/fft.cuh"
#include <cstdio>
#include <cstdlib>
#include <cmath>
#include <cstdint>
#include <vector>
#include <complex>

#define CHECK(x) do { cudaError_t s=(x); if(s!=cudaSuccess) {fprintf(stderr,"%s: %s\n",#x,cudaGetErrorString(s));exit(2);} } while(0)
__global__ void roots_for_test(double2* p) {
    unsigned i=blockDim.x*blockIdx.x+threadIdx.x;
    sincospi(ldexp(double(i),-27),&p[i].y,&p[i].x);
}
unsigned rev(unsigned i,int m) {
    unsigned a=0;
    for(int j=0;j<m;j++) {a=2*a+(i&1);i>>=1;}
    return a;
}
int main(int argc,char** argv) {
    int gpu=argc>1?atoi(argv[1]):7;
    int maxm=argc>2?atoi(argv[2]):28;
    CHECK(cudaSetDevice(gpu));
    double2 *r,*a;
    CHECK(cudaMalloc(&r,(size_t(1)<<27)*sizeof(*r)));
    CHECK(cudaMalloc(&a,(size_t(1)<<maxm)*sizeof(*a)));
    roots_for_test<<<(1<<27)/256,256>>>(r);
    const long double tau=2*acosl(-1.L);
    for(int m=0;m<=maxm;m++) {
        int n=1<<m;
        CHECK(cudaMemset(a,0,n*sizeof(*a)));
        std::vector<std::pair<int,double2>> xs;
        if(n<=512) {
            for(int j=0;j<n;j++)
                xs.push_back({j,make_double2(((17*j+11)%31-15)/16.,((11*j+13)%29-14)/16.)});
        } else {
            for(int j:{0,1,n/3,n/2+7,n-1})
                xs.push_back({j,make_double2((((17LL*j)%31)-15)/16.,(((11LL*j)%29)-14)/16.)});
        }
        long double l1=0;
        for(auto [j,x]:xs) {
            CHECK(cudaMemcpy(a+rev(j,m),&x,sizeof(x),cudaMemcpyHostToDevice));
            l1+=fabs(x.x)+fabs(x.y);
        }
        transform(a,r,n);
        CHECK(cudaGetLastError());
        CHECK(cudaDeviceSynchronize());
        double maxrelative=0;
        for(int q=0;q<(n<=1024?n:49);q++) {
            int k=n<=1024?q:uint64_t(q)*uint64_t(n-1)/48;
            std::complex<long double> expected=0.L;
            for(auto [j,x]:xs) {
                long double phi=-tau*(uint64_t(j)*k%unsigned(n))/n;
                expected+=std::complex<long double>(x.x,x.y)*std::complex<long double>(cosl(phi),sinl(phi));
            }
            double2 y;
            CHECK(cudaMemcpy(&y,a+k,sizeof(y),cudaMemcpyDeviceToHost));
            long double err=abs(std::complex<long double>(n*y.x,n*y.y)-expected)/l1;
            maxrelative=fmax(maxrelative,double(err));
        }
        printf("log2N=%2d  max error / mean L1 = %.4g\n",m,maxrelative);
        if(!(maxrelative<ldexp(1.,-43)))return 1;
    }
}
