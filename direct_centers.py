"""Independent, uncompressed, direct prime-pair sample. Standard Python 3.10+."""
from math import isqrt
lo,hi=262144,1048574
upper=2*hi+2
P=bytearray([1])*(upper+1)
P[0]=P[1]=0
for d in range(2,isqrt(upper)+1):
    if P[d]:P[d*d::d]=bytes((upper-d*d)//d+1)
def check(n,e):
    m=2*n+2*e
    labels=[x for x in range(3,m,2) if P[x] and P[m-x]]
    row=int(''.join('1' if P[x] and P[m-x] else '0' for x in range(m,-1,-1)),2)
    if row.bit_count()!=len(labels): raise ValueError('prime bit count')
    a,b=(n+3)//4,3*n//4
    # Every parent on BOTH sides is included. No parent primality test.
    mask=(((1<<(4*(b-a+1)))-1)//15)<<(4*a+2*e)
    if mask.bit_count()!=b-a+1:raise ValueError('target count')
    for q in reversed(labels):
        if not m<=4*q<=3*m: continue
        Y=(row-(1<<q))<<q
        mask&=~(Y|(Y>>2)|(Y<<2))
        if not mask: return b-a+1
    raise ValueError((n,e,((mask&-mask).bit_length()-1-2*e)//4))
def main():
    cases={lo,lo+2,262250,267802,267876,524286,524288,hi-2,hi}
    for k in range(48):
        # One reproducible interior point from every full C interval.
        cases.add(lo+16384*k+2*((2639*k+1933)%8192))
    total=sum(check(n,e) for n in sorted(cases) for e in (0,1))
    print(f'PASS independent Python checks on {len(cases)} even rows, both branches, {total} central integer positions, no use of reflection.')
    print('Rows:',','.join(map(str,sorted(cases))))
if __name__=='__main__': main()
