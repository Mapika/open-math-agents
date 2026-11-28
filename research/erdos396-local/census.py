from math import factorial,prod,comb
from itertools import count
def vp(n,p):
    a=0
    while n and n%p==0: n//=p;a+=1
    return a
def kummer(n,p):
    c=t=0
    while n:
        n,d=divmod(n,p);c=(2*d+c)//p;t+=c
    return t
def window(r,L,p):return sum(vp(r-i,p) for i in range(L))
def census(L):
    ok={};total={}
    for p in range(2,L+1):
        if any(p%i==0 for i in range(2,int(p**.5)+1)):continue
        a=next(a for a in count() if p**a>L)
        t=max(a,vp(factorial(L),p));q=p**t;total[p]=q
        ok[p]=sum(window(r,L,p)<=kummer(r,p) for r in range(L,q))
    return ok,total
if __name__=='__main__':
    for L in [18,19]:
        ok,total=census(L)
        print(L,[(p,ok[p],total[p]) for p in ok],prod(ok.values()),prod(total.values()))
    examples=0
    for p in [2,3,5,7]:
        for t in range(4):
            q=p**t
            for r in range(q):
                for L in range(8):
                    want=r>=L and window(r,L,p)<=kummer(r,p)
                    for m in range(9):
                        n=r+m*q
                        if n<L:continue
                        if want:assert window(n,L,p)<=kummer(n,p)
                        if n<=500:assert kummer(n,p)==vp(comb(2*n,n),p)
                    if r<L:
                        K=max(12+L+t,kummer(r,p)+2);n=p**K+r
                        assert window(n,L,p)>kummer(n,p)
                    examples+=1
    print(examples,'residue cases')
