// Somas parciais exatas com arredondamento dirigido (ponto fixo 2^-P), para
// S1 = sum I(m)^2/(m(m+1)), S2 = sum I(m) q(m)/(m(m+1)), S3 = sum q(m)^2/(m(m+1)),  N <= m < X,
// I(m) = 1 - sum_{k<=N} mu(k) floor(m/k),  q(m) = floor(m/N).
// Saida: floor/ceil inteiros (base 10) de 2^P * S_j.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
typedef unsigned __int128 u128; typedef __int128 i128;
#define P 80
static void pr(i128 v){ char b[64]; int i=63; b[i]=0; int neg=v<0; u128 u=neg?(u128)(-v):(u128)v;
  if(!u){printf("0");return;} while(u){b[--i]='0'+(int)(u%10);u/=10;} if(neg)b[--i]='-'; printf("%s",b+i);}
// floor and ceil of n*2^P/den for signed n
static void fc(i128 n, uint64_t den, i128 *f, i128 *c){
  int neg = n<0; u128 a = neg?(u128)(-n):(u128)n; u128 num = a<<P; u128 qq=num/den, r=num%den;
  i128 lo=(i128)qq, hi=(i128)qq+(r?1:0);
  if(!neg){*f=lo;*c=hi;} else {*f=-hi;*c=-lo;}
}
int main(int argc,char**argv){
  long N=atol(argv[1]); long X=atol(argv[2]);
  int *mu=calloc(N+1,sizeof(int));
  for(long k=1;k<=N;k++) mu[k]=atoi(argv[3+k-1]);
  // I(m) via incremento: I(m)-I(m-1) = -sum_{k|m,k<=N} mu(k); I(0)=1
  const long BS=1<<22; int *d=malloc(sizeof(int)*BS);
  long long I=1; // I(0)
  i128 f1=0,c1=0,f2=0,c2=0,f3=0,c3=0;
  for(long base=1; base<X; base+=BS){
    long end=base+BS; if(end>X) end=X; long len=end-base;
    memset(d,0,sizeof(int)*len);
    for(long k=1;k<=N;k++) if(mu[k]){ long s=((base+k-1)/k)*k; for(long m=s;m<end;m+=k) d[m-base]-=mu[k]; }
    for(long m=base;m<end;m++){
      I += d[m-base];
      if(m<N) continue;
      long long q=m/N; uint64_t den=(uint64_t)m*(uint64_t)(m+1);
      i128 f,c;
      fc((i128)I*I,den,&f,&c); f1+=f; c1+=c;
      fc((i128)I*q,den,&f,&c); f2+=f; c2+=c;
      fc((i128)q*q,den,&f,&c); f3+=f; c3+=c;
    }
  }
  pr(f1);printf(" ");pr(c1);printf("\n");pr(f2);printf(" ");pr(c2);printf("\n");pr(f3);printf(" ");pr(c3);printf("\n");
  return 0;
}
