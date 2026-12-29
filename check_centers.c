/* Finite check only. One bit per odd prime. For all even n in the range,
   every central INTEGER p (tested up to reflection), and e in {0,1},
   require four genuine primes, q distinct from r, error <= 2.
   Usage: cc -std=c11 -O3 -march=native check_centers.c -o check_centers
          ./check_centers 262144 524286
   Tables refer to i -> 2i+1. For h=n+e the opposite label has index h-1-i.
   Test s=2p+e-1 via i+j in {s-1,s,s+1}. */
#ifdef MINIMAL_CRT
extern int printf(const char *,...);
extern int atoi(const char *);
#else
#include <stdio.h>
#include <stdlib.h>
#endif
typedef unsigned long long W;
_Static_assert(sizeof(W)==8, "need a 64-bit word");
#define CAP 1048576
#define WORDS (CAP/64+4)
#define STEPS 128
static W primal[WORDS], mirror[WORDS], row[WORDS], shifted[WORDS], remaining[WORDS];
static unsigned char composite[2*CAP];
static int qs[CAP];
static W read64(const W *tab,int b) {
  const unsigned w=(unsigned)b>>6, r=(unsigned)b&63u;
  return r ? ((tab[w]>>r)|(tab[w+1]<<(64-r))) : tab[w];
}
static int bit(const W* a,int i){ return (int)((a[i>>6]>>(i&63))&1); }
static int first(W x) { return __builtin_ctzll(x); }
static void sieve(void){
  composite[1]=1;
  for(int p=3;p*p<2*CAP;p+=2) if(!composite[p])
    for(int j=p*p;j<2*CAP;j+=2*p) composite[j]=1;
  for(int i=0;i<CAP;i++) if(!composite[2*i+1]){
    primal[i/64]|=1ULL<<(i%64);
    int j=CAP-1-i;
    mirror[j/64]|=1ULL<<(j%64);
  }
}
static long long checked, fallback, missing;
static void check(int n,int e) {
  const int h=n+e, low=(h+1)/4, high=h-1-low, nw=(h+63)/64;
  const int p0=(n+3)/4, s0=2*p0+e-1, count=h-s0, words=(count+63)/64;
  for(int w=0;w<nw;w++) row[w]=primal[w]&read64(mirror,CAP-h+64*w);
  if(h%64)row[nw-1]&=(1ULL<<(h%64))-1;
  row[nw]=0;
  for(int w=0;w<nw;w++){
    W x=row[w];
    shifted[w]=x|(x<<1)|(x>>1)|(w ? row[w-1]>>63:0)|(row[w+1]<<63);
  }
  shifted[nw]=0;
  int nq=0;
  for(int w=low/64;w<=high/64;w++){
    W v=row[w];
    while(v){
      int i=w*64+first(v);
      if(low<=i && i<=high) qs[nq++]=i;
      v&=v-1;
    }
  }
  checked+=n/2-p0+1;
  for(int w=0;w<words;w++) remaining[w]=0x5555555555555555ULL;
  if(count%64) remaining[words-1]&=(1ULL<<(count%64))-1;
  /* Conservative pass. Ignore all three targets near the diagonal.
     The exact fallback enumerates every missed position. */
  for(int a=0;a<nq && a<STEPS && qs[a]<=s0;a++) {
    int i=qs[a], base=s0-i, off=base>>6, b=base&63;
    int pos=2*i-s0, u=(pos-1)/64, v=(pos+1)/64;
    W oldU=0, oldV=0;
    if((unsigned)u<(unsigned)words) oldU=remaining[u];
    if((unsigned)v<(unsigned)words) oldV=remaining[v];
    if(b){
      for(int w=0;w<words;w++)
        remaining[w]&=~((shifted[off+w]>>b)|(shifted[off+w+1]<<(64-b)));
    }else{
      for(int w=0;w<words;w++)remaining[w]&=~shifted[off+w];
    }
    if((unsigned)u<(unsigned)words) remaining[u]=oldU;
    if((unsigned)v<(unsigned)words) remaining[v]=oldV;
  }
  for(int w=0;w<words;w++){
    W v=remaining[w];
    while(v){
      int s=s0+64*w+first(v);
      int accepted=0;
      fallback++;
      for(int a=0;a<nq && !accepted && qs[a]<=s+1;a++){
        int i=qs[a],j=s-i;
        if(j>=1 && j+1<h && (j<i-1 || j>i+1)) accepted=bit(shifted,j);
        else for(int k=j-1;k<=j+1;k++)
          if(0<=k && k<h && k!=i && bit(row,k)){accepted=1;break;}
      }
      if(!accepted){
        if(missing<32) printf("missing n=%d e=%d p=%d\n",n,e,(s-e+1)/2);
        missing++;
      }
      v&=v-1;
    }
  }
}
int main(int argc,char **argv){
  if(argc!=3)return 2;
  int lo=atoi(argv[1]),hi=atoi(argv[2]);
  if(lo<262144 || hi>=CAP || hi<lo || lo%2 || hi%2)return 2;
  sieve();
  for(int n=lo;n<=hi;n+=2) {check(n,0);check(n,1);}
  printf("even [%d,%d] both e, central integers p<=n/2, error<=2 checked=%lld fallback=%lld missing=%lld\n",lo,hi,checked,fallback,missing);
  return missing?1:0;
}
