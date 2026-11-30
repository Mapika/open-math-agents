/* Certify the Laurent coefficients of (1+x)/((qx-1)R(x)^3).
   All inputs represent signed integers divided by 2^224. */
#include <assert.h>
#include <stdio.h>
#include <stdlib.h>
#include <gmp.h>
enum { width=1131, chunk=8192, overlap=128, ring=chunk+overlap+1,
       M=6852224, last=20000000-2*M, early=20000, bits=224 };
static mpz_t weights[width],v[3][width],u[3],buf[ring],power[early];
int main(void){
    mpz_t one,rad,dec,radlo,tmp,acc,limit,low;
    mpz_inits(one,rad,dec,radlo,tmp,acc,limit,low,NULL);
    mpz_setbit(one,bits);mpz_setbit(low,bits-71);mpz_mul_ui(limit,one,4096);
    FILE *f=fopen("q224.txt","r");assert(f);
    assert(mpz_inp_str(rad,f,10));assert(mpz_inp_str(dec,f,10));
    assert(mpz_cmp(rad,one)>0 && mpz_cmp(dec,one)<0 && mpz_sgn(dec)>0);
    int lags[width],count=0;
    for(int j=1;j<width;j++){
        mpz_init(weights[j]);assert(mpz_inp_str(weights[j],f,10));assert(mpz_cmpabs(weights[j],one)<=0);
        if(mpz_sgn(weights[j]))lags[count++]=j;
    }
    assert(!mpz_inp_str(tmp,f,10));fclose(f);
    mpz_sub_ui(radlo,rad,1);
    mpz_init_set(power[0],one);
    for(int i=1;i<early;i++){mpz_init(power[i]);mpz_mul(power[i],power[i-1],radlo);mpz_fdiv_q_2exp(power[i],power[i],bits);}
    for(int j=0;j<ring;j++)mpz_init(buf[j]);
    for(int a=0;a<3;a++){mpz_init(u[a]);for(int j=0;j<width;j++)mpz_init(v[a][j]);}
    int begin=0;
    for(int n=0;begin<=last;n++){
        for(int a=0;a<3;a++)mpz_set_ui(u[a],0);
        for(int l=0;l<count && lags[l]<=n;l++){
            int j=lags[l],k=(n-j)%width;
            for(int a=0;a<3;a++)mpz_addmul(u[a],weights[j],v[a][k]);
        }
        if(n)mpz_addmul(u[2],rad,v[1][(n-1)%width]);
        for(int a=0;a<3;a++){
            mpz_tdiv_q_2exp(u[a],u[a],bits);
            if(a)mpz_add(u[a],u[a],u[a-1]);else if(!n)mpz_add(u[a],u[a],one);
            assert(mpz_cmpabs(u[a],limit)<0);mpz_set(v[a][n%width],u[a]);
        }
        mpz_set(buf[n%ring],u[2]);
        int end=begin+chunk-1;if(end>last)end=last;
        if(n==end+overlap){
            mpz_set_ui(acc,0);
            for(int s=n-1;s>=begin;s--){
                mpz_add(acc,acc,buf[(s+1)%ring]);mpz_mul(acc,acc,dec);
                mpz_tdiv_q_2exp(acc,acc,bits);
                mpz_mul_ui(tmp,one,1024);assert(mpz_cmpabs(acc,tmp)<0);
                if(s<=end){
                    assert(mpz_cmp(acc,low)>0);
                    if(s<early){mpz_mul_ui(tmp,acc,4);assert(mpz_cmp(tmp,power[s])<0);}
                }
            }
            begin=end+1;
        }
    }
    puts("Positive third contribution verified through center index 20,000,000.");
}
