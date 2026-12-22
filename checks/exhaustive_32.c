// All 3^16 class occupancies of the blow-up with m = 1, 2 points per class, compared with the exact formula.
#include <stdio.h>
#include <string.h>
int C[5]={1,2,4,8,15},m,lim,x[16];long best[200];
void rec(int i,int h,long c){
  if(i==16){ if(c<best[h])best[h]=c; return;}
  int nb=0; for(int j=0;j<5;j++){int k=i^C[j]; if(k<i) nb+=x[k];}
  for(int v=0;v<=m;v++){ x[i]=v; rec(i+1,h+v,c+(long)v*nb);} }
int main(){ for(m=1;m<=2;m++){ for(int h=0;h<200;h++)best[h]=1L<<40; rec(0,0,0); int n=16*m;
  for(int h=6*m;h<=8*m;h++){ long P=2*best[h]+5L*m*(8*m-h);
   printf("m=%d h=%d minB=%ld formula=%d P=%ld formula=%d  BCL*n^2: %.4f\n",m,h,best[h],m*(h-4*m),P,32*m*m-3*m*h,
     (double)((n-2*h)*n/4.0 > h*h/4.0 ? (n-2*h)*n/4.0 : h*h/4.0)); } } }
