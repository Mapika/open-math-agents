/* Interval certificate for the normalized Laurent packets. All arithmetic
   is integer arithmetic with common denominator 2^448. */
#include <assert.h>
#include <stdio.h>
#include <gmp.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
enum { bits=448, depth=11, length=6852224, width=1131,
       chunk=256, overlap=384, window=chunk+overlap+2 };
int main(int argc,char **argv){
    const int first = argc>1?atoi(argv[1]):3, last = argc>2?atoi(argv[2]):depth;
    assert(3<=first && last<=depth && first<=last);
    const int stop = argc>3?atoi(argv[3]):length;
    assert(stop>0 && stop<=length);
    mpz_t one,rad,beta,lg,small[23],states[depth+1][width],pending[depth+1][chunk],packet[depth+1][window],back[depth+1],btmp,t,a,lim,low,mn[depth+1],max[depth+1];
    mpz_inits(one,rad,beta,lg,btmp,t,a,lim,low,NULL);mpz_setbit(one,bits);
    FILE *f=fopen("params.txt","r");assert(f);
    assert(mpz_inp_str(rad,f,10) && mpz_inp_str(beta,f,10) && mpz_inp_str(lg,f,10));
    assert(mpz_cmp(rad,one)>0 && mpz_sgn(lg)>0 && mpz_cmp(lg,one)<0);
    mpz_mul_ui(t,beta,5);assert(mpz_sgn(beta)>0 && mpz_cmp(t,one)<0);
    for(int j=1;j<=22;j++){mpz_init(small[j]);assert(mpz_inp_str(small[j],f,10));assert(mpz_cmpabs(small[j],one)<0);} assert(!mpz_inp_str(t,f,10));fclose(f);
    for(int k=1;k<=last;k++){
        mpz_inits(back[k],mn[k],max[k],NULL);mpz_set(mn[k],one);
        for(int j=0;j<width;j++)mpz_init(states[k][j]);
        for(int j=0;j<chunk;j++)mpz_init(pending[k][j]);
        for(int j=0;j<window;j++)mpz_init(packet[k][j]);
    }
    mpz_setbit(lim,bits+110);mpz_setbit(low,bits-90);
    for(int st=0;st<((stop+chunk-1)/chunk)*chunk+overlap;st+=chunk){
        /* Backward geometric sweep for the remote lag. The first unused
           value lies >=384 positions ahead of each requested lag sample. */
        for(int k=1;k<=last;k++){
            mpz_set_ui(a,0);
            for (int j=chunk+overlap-1;j>=0;j--){
                int idx=st+j-1130;
                mpz_mul(a,a,beta);mpz_tdiv_q_2exp(a,a,bits);
                if(idx>=0)mpz_add(a,a,states[k][idx%width]);
                if(j<chunk){mpz_mul(pending[k][j],lg,a);mpz_tdiv_q_2exp(pending[k][j],pending[k][j],bits);}
            }
        }
        for(int jj=0;jj<chunk;jj++){
            int n=st+jj;
            for(int k=1;k<=last;k++){
                mpz_set_ui(t,0);
                for(int j=1;j<=22 && j<=n;j++)
                    mpz_addmul(t,small[j],states[k][(n-j)%width]);
                mpz_tdiv_q_2exp(t,t,bits);mpz_add(t,t,pending[k][jj]);
                if(k>1)mpz_add(t,t,states[k-1][n%width]);
                else if(n==0)mpz_add(t,t,one);
                else if(n==1)mpz_add(t,t,rad);
                assert(mpz_cmpabs(t,lim)<0);mpz_set(states[k][n%width],t);
                if(k>=first)mpz_set(packet[k][n%window],t);
            }
            if(n>=chunk+overlap-1 && (n-(chunk+overlap-1))%chunk==0){
                int beg=n+1-chunk-overlap;
                for(int k=first;k<=last;k++){
                    for(int h=1;h<=k-2;h++)mpz_set_ui(back[h],0);
                    for(int m=n;m>=beg;m--){
                        mpz_set(t,packet[k][m%window]);
                        for(int h=1;h<=k-2;h++){
                            mpz_mul(back[h],back[h],beta);mpz_tdiv_q_2exp(back[h],back[h],bits);mpz_add(back[h],back[h],t);mpz_set(t,back[h]);
                            assert(mpz_cmpabs(t,lim)<0);
                            if(m==0)assert(mpz_cmp(t,low)>0);
                        }
                        if(m<beg+chunk && m<stop){
                            if(mpz_cmp(t,mn[k])<0)mpz_set(mn[k],t);
                            if(mpz_cmp(t,max[k])>0)mpz_set(max[k],t);
                            if(mpz_cmp(t,low)<=0){gmp_printf("failure k=%d index=%d val=%Zd\n",k,m,t);return 1;}
                        }
                    }
                }
            }
        }
    }
    for(int k=first;k<=last;k++)printf("k=%d n<%d min %.7g max %.7g\n",k,stop,mpz_get_d(mn[k])/mpz_get_d(one),mpz_get_d(max[k])/mpz_get_d(one));
}
