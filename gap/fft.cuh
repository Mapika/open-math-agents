#pragma once
#include <cuda_runtime.h>

// Certified binary64 complex radix-two DIT FFT. Roots have POSITIVE sign
// and denominator 2^28. The input is in bit-reversed order; output is
// the negative-sign DFT divided by N, in natural order.
namespace packet_fft {
__device__ __forceinline__ void butterfly(double2& a, double2& b, double2 w) {
    // Multiply by conjugate(w). Explicit instructions specify rounding.
    double re = __dadd_rn(__dmul_rn(w.x, b.x), __dmul_rn(w.y, b.y));
    double im = __dsub_rn(__dmul_rn(w.x, b.y), __dmul_rn(w.y, b.x));
    double2 p = make_double2(__dmul_rn(0.5, __dadd_rn(a.x, re)),
                             __dmul_rn(0.5, __dadd_rn(a.y, im)));
    b = make_double2(__dmul_rn(0.5, __dsub_rn(a.x, re)),
                     __dmul_rn(0.5, __dsub_rn(a.y, im)));
    a = p;
}

// A contiguous group of 2*blockDim.x inputs performs all small stages
// without writing intermediate data to global memory.
static __global__ void small(double2* data, const double2* roots) {
    __shared__ double2 local[512];
    const unsigned i = threadIdx.x, n = 2*blockDim.x, base = blockIdx.x*n;
    local[i] = data[base+i];
    local[i+blockDim.x] = data[base+i+blockDim.x];
    __syncthreads();
    for (unsigned h=1, shift=27; h<n; h*=2, --shift) {
        const unsigned j = i & (h-1), k = 2*(i-j)+j;
        double2 a=local[k], b=local[k+h];
        butterfly(a,b,roots[j<<shift]);
        local[k]=a;
        local[k+h]=b;
        __syncthreads();
    }
    data[base+i]=local[i];
    data[base+i+blockDim.x]=local[i+blockDim.x];
}

static __global__ void stage(double2* data, const double2* roots, unsigned h, unsigned shift) {
    const unsigned i=blockDim.x*blockIdx.x+threadIdx.x;
    const unsigned j=i&(h-1), k=2*(i-j)+j;
    double2 a=data[k], b=data[k+h];
    butterfly(a,b,roots[j<<shift]);
    data[k]=a;
    data[k+h]=b;
}
}

inline void transform(double2* a, const double2* roots, int N) {
    if (N==1) return;
    unsigned t=N<512?unsigned(N)/2:256u;
    packet_fft::small<<<N/(2*t),t>>>(a,roots);
    for (unsigned h=512,shift=18; h<unsigned(N); h*=2,--shift)
        packet_fft::stage<<<N/512,256>>>(a,roots,h,shift);
}
