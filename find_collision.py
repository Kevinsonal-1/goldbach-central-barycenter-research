"""Find indistinguishable admissible labels in a single real Goldbach parent position."""
from math import isqrt,gcd,prod
D=30030
n=262144
M=2*n+2
spf=list(range(M+1))
for i in range(2,isqrt(M)+1):
    if spf[i]==i:
        for j in range(i*i,M+1,i):
            if spf[j]==j:spf[j]=i
def prime(x):return 1<x<=M and spf[x]==x
for e in (0,1):
    m=2*n+2*e
    t=n//8
    L=[q for q in range(m//4+1,3*m//4-D,2) if prime(q) and prime(m-q) and prime(q+D) and prime(m-q-D)]
    for p in range(n//2+1,3*n//4,2):
        if not prime(p) or not prime(n-p):continue
        for j in (3,2,4,1,5,0,6):
            y=4*p+2*e+2*j-6
            for q in L:
                r=y-q
                if r>=m-2 or r<=D+2 or not prime(r) or not prime(r-D):continue
                s=m-r
                if not prime(s) or prime(s+D):continue
                a=spf[s+D];b=(s+D)//a
                if a<100 or a==b or not prime(b):continue
                coords=[p,n-p,q,m-q,r,s,q+D,m-q-D,r-D,a,b]
                if len(set(coords))!=len(coords):continue
                print(dict(n=n,p=p,e=e,j=j,t=t,m=m,y=y,q=q,r=r,s=s,a=a,b=b))
                print(coords)
                raise SystemExit(0)
raise SystemExit("no example")

