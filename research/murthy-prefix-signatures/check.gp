{
for(n=1,31,
 if(n==1, print([n,1,0,1,1]); next);
 f=factor(n); p=f[1,1]; e=f[1,2]; u=n/p^e;
 b=10^(n-#digits(n));
 q=nextprime(sqrtnint(n*b/u,e));
 while(u*q^e<n*b || u%q==0,q=nextprime(q+1));
 m=u*q^e;
 if(m>=(n+1)*b || !isprime(q) || vecsort(Vec(factor(m)[,2]))!=vecsort(Vec(f[,2])),error("invalid"));
 print([n,p,e,q,m])
)
}
