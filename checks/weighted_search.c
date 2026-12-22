// Heuristic local search over unequal class sizes. Usage: ./weighted_search ALPHA SEED SECONDS
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
#include <string.h>
#include <time.h>
int nb[16];static double W[65536],I[65536];double al;
double ev(double*w){W[0]=I[0]=0;for(int A=1;A<65536;A++){int v=__builtin_ctz(A),B=A&(A-1);W[A]=W[B]+w[v];I[A]=I[B]+w[v]*W[nb[v]&B];}
 double b=1;for(int T=0;T<65536;T++){double r=al-W[T];if(r<-1e-12)continue;int C=65535^T;if(I[T]>=b)continue;
  for(int M=C;M;M&=M-1){int p=__builtin_ctz(M);if(w[p]+1e-12<r)continue;int D=C^(1<<p);
   double c=I[T]+r*W[nb[p]&T]+I[D]+(w[p]-r)*W[nb[p]&D];if(c<b)b=c;}}return b;}
double R(){return rand()/(RAND_MAX+1.0);}
int main(int a,char**v){al=atof(v[1]);srand(atoi(v[2]));double lim=atof(v[3]);int C[5]={1,2,4,8,15};
 for(int i=0;i<16;i++)for(int j=0;j<5;j++)nb[i]|=1<<(i^C[j]);
 double g=fmax((2*al-1)/4,(1-al)*(1-al)/4),L=(3*al-1)/16;double u[16];for(int i=0;i<16;i++)u[i]=1/16.;
 double G=0,BW[16];time_t t0=time(0);int first=1;double chk=ev(u);
 while(time(0)-t0<lim){double w[16],s=0;double mix=first?0:R();
  for(int i=0;i<16;i++){w[i]=(1-mix)/16+mix*(R()<.5?0:-log(1-R()));s+=w[i];}for(int i=0;i<16;i++)w[i]/=s;
  if(!first&&R()<.4){for(int i=0;i<16;i++)w[i]=(1-mix)/16;w[0]+=mix*(1+al)/2;w[1]+=mix*(1-al)/2;}
  double b=ev(w),st=.03;int f=0;while(st>1e-6&&time(0)-t0<lim){double x[16];memcpy(x,w,sizeof x);int k=1+rand()%4;
   for(int q=0;q<k;q++){int i=rand()%16,j=rand()%16;double d=st*R();if(d>x[i])d=x[i];x[i]-=d;x[j]+=d;}
   double e=ev(x);if(e>b+1e-13){b=e;memcpy(w,x,sizeof x);f=0;}else if(++f>150){st/=2;f=0;}}
  if(b>G){G=b;memcpy(BW,w,sizeof w);}first=0;}
 printf("al=%.5f seed=%s g=%.6f L=%.6f uniform=%.6f best=%.6f excess=%.2e w:",al,v[2],g,L,chk,G,G-fmax(g,L));for(int i=0;i<16;i++)printf(" %.4f",BW[i]);puts("");}
