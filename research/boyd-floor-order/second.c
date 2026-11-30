/* Coefficients of 1/R(rz) and (1+rz)/R(rz)^2 in Q160 arithmetic. */
#include <assert.h>
#include <stdio.h>
#include <gmp.h>
#include <stdlib.h>
#define WIDTH 1131
#define M 6852224
int main(void) {
    FILE *f=fopen("q160.txt","r");assert(f);
    mpz_t one,rad,weight[WIDTH],h[WIDTH],g[WIDTH],x,y,temp,lim,low,power,radlo;
    mpz_inits(one,rad,x,y,temp,lim,low,power,radlo,NULL);
    mpz_setbit(one,160);mpz_setbit(low,160-75);mpz_mul_ui(lim,one,3);
    assert(mpz_inp_str(rad,f,10));assert(mpz_cmp(rad,one)>0 && mpz_cmp(rad,lim)<0);
    mpz_set(power,one);mpz_sub_ui(radlo,rad,1);
    int lag[WIDTH],count=0;
    for(int j=0;j<WIDTH;j++){mpz_init(h[j]);mpz_init(g[j]);mpz_init(weight[j]);}
    for(int j=1;j<WIDTH;j++){
        assert(mpz_inp_str(weight[j],f,10));assert(mpz_cmpabs(weight[j],one)<=0);
        if(mpz_sgn(weight[j]))lag[count++]=j;
    }
    assert(!mpz_inp_str(temp,f,10));fclose(f);
    for(int n=0;n<=M;n++){
        mpz_set_ui(x,0);mpz_set_ui(y,0);
        for(int i=0;i<count && lag[i]<=n;i++){
            int j=lag[i],k=(n-j)%WIDTH;
            mpz_addmul(x,weight[j],h[k]);mpz_addmul(y,weight[j],g[k]);
        }
        mpz_tdiv_q_2exp(x,x,160);
        if(n==0)mpz_add(x,x,one);
        if(n>0)mpz_addmul(y,rad,h[(n-1)%WIDTH]);
        mpz_tdiv_q_2exp(y,y,160);mpz_add(y,y,x);
        assert(mpz_cmpabs(x,lim)<0 && mpz_cmpabs(y,lim)<0);
        if(n>0){
            assert(mpz_cmp(y,low)>0);
            if(n<3000){
                mpz_mul(power,power,radlo);mpz_fdiv_q_2exp(power,power,160);
                mpz_mul_ui(temp,y,4);mpz_submul_ui(temp,power,3);
                assert(mpz_sgn(temp)<0);
            }
        }
        mpz_set(h[n%WIDTH],x);mpz_set(g[n%WIDTH],y);
    }
    puts("Positive weighted impulse and upper bounds through 6852224 verified.");
    return 0;
}
