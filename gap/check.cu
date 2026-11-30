#include <cuda_runtime.h>
#include "fft.cuh"
#include <cassert>
#include <cstdio>
#include <cmath>
#include <algorithm>
#include <climits>
#include <cstdlib>
#include <cstdint>
using namespace std;
using uint=unsigned int;
constexpr uint logMaster=28,master=1u<<logMaster, mask=master-1;
struct Job {int k,s,j,N; long long iu; double r,odd,even, es[4],b;};
static_assert(sizeof(Job)==88);
#define CUDA(x) do {cudaError_t err=(x);if(err!=cudaSuccess){fprintf(stderr,"CUDA failure %s %d: %s\n",__FILE__,__LINE__,cudaGetErrorString(err));exit(2);}}while(0)
__device__ double2 cmul(double2 x,double2 y){return make_double2(__fma_rn(x.x,y.x,-x.y*y.y),__fma_rn(x.x,y.y,x.y*y.x));}
__global__ void table(double2*roots,const double2*seeds) {
 uint i=blockDim.x*blockIdx.x+threadIdx.x;
 roots[i]=cmul(seeds[i>>14],seeds[16384+(i&16383)]);
}
__device__ double sumwarp(double x){
 for(int s=16;s;s/=2) x+=__shfl_down_sync(0xffffffff,x,s);
 return x;
}
__device__ double addblock(double x){
 __shared__ double a[8];
 x=sumwarp(x);if(threadIdx.x%32==0)a[threadIdx.x/32]=x;
 __syncthreads();double y=threadIdx.x<8?a[threadIdx.x]:0.;
 __syncthreads();return sumwarp(y);
}
__global__ void input(Job p,int ln,const double2* roots,double2* data,double* sums){
 uint i=blockIdx.x*blockDim.x+threadIdx.x;
 double h1=0,l1=0;
 if(i<p.N){
  uint ix=i<<(logMaster-ln);
  double2 z=roots[ix];
  double re=5+p.odd*z.x,im=p.even*z.y;
  const uint e[]={2,4,22,1130};
  for(int j=0;j<4;j++){double2 v=roots[(ix*e[j])&mask]; re-=p.es[j]*v.x;im-=p.es[j]*v.y;}
  double m=p.b/(re*re+im*im);
  double2 w=make_double2(m*re,-m*im), v=make_double2(1,0);
  for(unsigned k=p.k;k;k>>=1){
    if(k&1)v=cmul(v,w);
    if(k>>1)w=cmul(w,w);
  }
  h1=fabs(v.x)+fabs(v.y);
  const double q=0x1.49ea8d4af5868p+2;
  z.x*=p.r;z.y*=p.r;
  double2 z1=make_double2(1-q*z.x,-q*z.y),z2=make_double2(1+z.x,z.y);
  v=cmul(v,cmul(cmul(z1,z1),z2));l1=fabs(v.x)+fabs(v.y);
  data[__brev(i)>>(32-ln)]=v;
 }
 double a=addblock(l1),b=addblock(h1);
 if(threadIdx.x==0){atomicAdd(sums,a);atomicAdd(sums+1,b);}
}
__global__ void lower(Job p,const double2* data,unsigned long long* minbits){
 unsigned i=blockIdx.x*blockDim.x+threadIdx.x;
 double x=INFINITY;
 if(i<=p.j-p.s){
  x=data[(p.s+i)&(p.N-1)].x;
  // Any nonpositive or nonfinite value forces rejection.
  if(!(x>0.)||!isfinite(x))x=0.;
 }
 for(int d=16;d;d/=2)x=fmin(x,__shfl_down_sync(0xffffffff,x,d));
 if(threadIdx.x%32==0)atomicMin(minbits,__double_as_longlong(x));
}
int main(int argc,char**argv){
 assert(argc>=5);
 int dev=atoi(argv[1]),first=atoi(argv[2]),last=atoi(argv[3]);
 CUDA(cudaSetDevice(dev));
 double2 *roots,*seeds,*data;double*out;unsigned long long *bits;
 CUDA(cudaMalloc(&roots,master*sizeof(*roots)));
 CUDA(cudaMalloc(&seeds,32768*sizeof(*seeds)));CUDA(cudaMalloc(&data,(1u<<27)*sizeof(*data)));
 CUDA(cudaMalloc(&out,2*sizeof(*out)));CUDA(cudaMalloc(&bits,sizeof(*bits)));
 FILE*f=fopen("roots.bin","rb");assert(f);double2*host=new double2[32768];assert(fread(host,sizeof(*host),32768,f)==32768);fclose(f);
 CUDA(cudaMemcpy(seeds,host,32768*sizeof(*host),cudaMemcpyHostToDevice));table<<<master/256,256>>>(roots,seeds);CUDA(cudaGetLastError());
 f=fopen(argv[4],"rb");assert(f);
 Job p;int failed=0,ntiles=0,lastk=0,nexts=0;double worst=INFINITY,minsign=INFINITY;
 while(fread(&p,sizeof(p),1,f)==1){
    if(p.k<first||p.k>last)continue;
    int L=__builtin_ctz(p.N);assert(L<=27&&p.N==1<<L&&p.s<=p.j);
    if(p.k!=lastk){
      if(lastk){assert(nexts==6852224);printf("k=%d tiles=%d worst=%g min=%g failed=%d\n",lastk,ntiles,worst,minsign,failed);fflush(stdout);}
      assert(p.k==(lastk?lastk+1:first));lastk=p.k;nexts=0;
    }
    assert(p.s==nexts);nexts=p.j+1;
    CUDA(cudaMemset(out,0,16));
    input<<<(p.N+255)/256,256>>>(p,L,roots,data,out);CUDA(cudaGetLastError());
    transform(data,roots,p.N);CUDA(cudaGetLastError());
    unsigned long long init=0x7ff0000000000000ULL;
    CUDA(cudaMemcpy(bits,&init,8,cudaMemcpyHostToDevice));
    lower<<<(p.j-p.s+256)/256,256>>>(p,data,bits);CUDA(cudaGetLastError());
    double mn,ss[2];
    CUDA(cudaMemcpy(&mn,bits,8,cudaMemcpyDeviceToHost));
    CUDA(cudaMemcpy(ss,out,16,cudaMemcpyDeviceToHost));
    double l1=2*ss[0]/p.N, h1=2*ss[1]/p.N;
    // The factor two covers the rounding in the positive accumulation. Strict margin covers host rounding.
    double err=(ldexp(1.+L,-40)+ldexp((double)p.k,-36)/p.b)*l1 + ldexp(1.,-35)*h1 + 1.e-21;
    if(!(mn>2*err)){failed++;printf("FAIL k=%d s=%d..%d tilt=%lld N=%d lower=%.12g error=%.12g L=%.12g H=%.12g\n",p.k,p.s,p.j,p.iu,p.N,mn,err,l1,h1);fflush(stdout);}
    ntiles++;worst=fmin(worst,mn/err);minsign=fmin(minsign,mn);
 }
 assert(!ferror(f));fclose(f);assert(lastk==last&&nexts==6852224);
 printf("LAST k=%d tiles=%d worst=%.12g min=%.12g failed=%d\n",lastk,ntiles,worst,minsign,failed);
 return failed?1:0;
}
