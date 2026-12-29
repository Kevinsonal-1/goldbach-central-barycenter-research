"""Exact integer diagnostics on a finite sample. No external modules; no asymptotic inference."""
from fractions import Fraction
from functools import lru_cache
from math import isqrt
from array import array
from collections import Counter,defaultdict
import csv
from pathlib import Path
from statistics import median

D=10**12
def approx(z,k=14):
    # For 0 <= z <= 1/3, bound log((1+z)/(1-z)) by its positive series.
    w=z
    s=Fraction(0)
    for i in range(k):
        s+=2*w/(2*i+1)
        w*=z*z
    return s,s+2*w/((2*k+1)*(1-z*z))

L2,U2=approx(Fraction(1,3))

@lru_cache(None)
def log_interval(n):
    assert n>=2
    k=n.bit_length()-1
    lo,hi=approx(Fraction(n-(1<<k),n+(1<<k)))
    return k*L2+lo,k*U2+hi

def factor_interval(m,l):
    a,b=log_interval(m)
    x,y=log_interval(l)
    low=(D*l*(1-y/a))//1
    high=-((-D*l*(1-x/b))//1)
    assert 0<low<=high
    return low,high,D*D//high,-((-D*D)//low)

def sieve(limit):
    # Unmarked n>=2 are prime. A composite has its least prime factor stored.
    F=array("H",[0])*(limit+1)
    for p in range(2,isqrt(limit)+1):
        if not F[p]:
            for i in range(p*p,limit+1,p):
                if not F[i]:F[i]=p
    return F

def sample(n,samples=24):
    mmax=2*n+2
    F=sieve(mmax)
    def prime(a):return 1<a<=mmax and F[a]==0
    t=n//8
    bound=1
    while (bound+1)**12<=t:bound+=1
    raw=[p for p in range(n//4+(n//4+1)%2,n//2,2) if 4*p>=n and prime(p) and prime(n-p)]
    # Deterministic evenly-spaced indices including the two endpoints.
    P=[raw[(len(raw)-1)*i//(samples-1)] for i in range(samples)]
    assert len(set(P))==samples and all(4*p>=n and 4*p<=3*n for p in P)
    for e in (0,1):
        m=2*n+2*e
        Q=[q for q in range(m//4+(m//4+1)%2,3*m//4+1,2)
           if 4*q>=m and prime(q) and prime(m-q)]
        L=[l for l in range(bound+1,isqrt(m)+1) if prime(l)]
        H=sum(Fraction(1,l) for l in L)
        weights={l:factor_interval(m,l) for l in L}
        for p in P:
            for j in range(7):
                y=4*p+2*e+2*j-6
                if m%3 and (y-m)%3:continue
                buckets=Counter()
                true=0
                for q in Q:
                    r=y-q
                    s=m-r
                    if s<=bound or r==q or not prime(r):continue
                    l=F[s]
                    if not l:true+=1
                    elif l>bound and prime(s//l):buckets[l]+=1
                T=true+sum(buckets.values())
                diag=sum(l*v for l,v in buckets.items())
                E=sum(l*v*(v-1) for l,v in buckets.items())
                assert T>0 and (T-true)**2<=H*(diag+E)
                A=len(buckets)
                B=sum(Fraction(1,l) for l,v in buckets.items() if v>=2)
                assert (T-true-A)**2<=B*E
                repeated=int(B*E<(T-A)**2)
                ratio=B*E/(T-A)**2 if T>A else Fraction(1,1)
                Elo=sum(weights[l][0]*v*(v-1) for l,v in buckets.items())
                Ehi=sum(weights[l][1]*v*(v-1) for l,v in buckets.items())
                Ilo=sum(weights[l][2] for l,v in buckets.items() if v>=2)
                Ihi=sum(weights[l][3] for l,v in buckets.items() if v>=2)
                assert 100*Ehi<=41*D*T*T or 100*Elo>41*D*T*T
                assert Ehi*Ihi<D*D*(T-A)**2 or Elo*Ilo>=D*D*(T-A)**2
                assert D*D*(T-true-A)**2<=Ehi*Ihi
                weighted_pass=int(100*Ehi<=41*D*T*T)
                weighted_repeated=int(Ehi*Ihi<D*D*(T-A)**2)
                weighted_ratio=(Ehi*Ihi)/(D*D*(T-A)**2) if T>A else 1

                yield dict(n=n,t=t,p=p,e=e,j=j,m=m,y=y,bound=bound,
                           count=T,true=true,composite=T-true,S=T-2*true,E=E,
                           diag=diag,primes=len(L),active=len(buckets),
                           E_over_T2=E/T**2,threshold=int(20*E<=11*T*T),
                           H=float(H),exact=int(H*(diag+E)<T*T),
                           repeated=repeated,repeated_ratio=float(ratio),H2=float(B),
                           weighted_ratio_upper=Ehi/(D*T*T),weighted_pass=weighted_pass,
                           weighted_repeated=weighted_repeated,weighted_residual_upper=weighted_ratio,
                           wElo=Elo,wEhi=Ehi,wIlo=Ilo,wIhi=Ihi,
                           coarse=int(H*(isqrt(m)*T+E)<T*T),
                           finite_ready=int(1000*isqrt(m)<=T and 125*H<=224))

def summary(R,name):
    V=sorted(x["E_over_T2"] for x in R)
    print(name,"cases",len(R),"threshold",sum(x["threshold"] for x in R),
          "exact",sum(x["exact"] for x in R),"coarse",sum(x["coarse"] for x in R),
          "ready",sum(x["finite_ready"] for x in R),"Tmin",min(x["count"] for x in R),
          "Pmin",min(x["true"] for x in R),"E/T2 min median p95 max",
          [round(a,6) for a in (V[0],median(V),V[int(.95*len(V))],V[-1])],flush=True)

if __name__=="__main__":
    rows=[]
    for n in [262144,262146,262148,1048576,1048578,4194304]:
        R=list(sample(n))
        summary(R,n)
        rows+=R
    summary(rows,"all")
    print("repeated",sum(x["repeated"] for x in rows),"/",len(rows),
          "largest ratio (decimal display)",max(x["repeated_ratio"] for x in rows))
    print("weighted passes",sum(x["weighted_pass"] for x in rows),"weighted repeated passes",sum(x["weighted_repeated"] for x in rows))
    print("weighted E/T^2 largest upper bound (decimal display)",max(x["weighted_ratio_upper"] for x in rows))
    print("weighted repeated largest ratio upper bound (decimal display)",max(x["weighted_residual_upper"] for x in rows))
    for d in [2,6]:
        groups=defaultdict(list)
        for x in rows:
            if abs(2*x["j"]-6)<=d:
                groups[(x["n"],x["e"],x["p"])].append(x)
        for tag in ["threshold","exact","repeated","weighted_pass","weighted_repeated"]:
            print("width",d,tag,sum(any(y[tag] for y in g) for g in groups.values()),"/",len(groups))
    for j in range(2):summary([x for x in rows if x["e"]==j],"e="+str(j))
    for k in range(3):summary([x for x in rows if x["m"]%3==k],"m%3="+str(k))
    assert len(rows)==1104
    assert sum(x["repeated"] for x in rows)==1104
    assert sum(x["weighted_repeated"] for x in rows)==1104
    out=Path(__file__).with_name("collision_sample.csv")
    with out.open("w",encoding="utf8",newline="") as f:
        writer=csv.DictWriter(f,fieldnames=rows[0].keys())
        writer.writeheader()
        writer.writerows(rows)

