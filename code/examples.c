/* Examples of section 6: plain FRACTRAN on exponent vectors (primes 2,3,5,7), first applicable fraction.
   (1) 49/20, 9/98, 10/21, 28 from 49: exponents e with 4*7^(3e) met; check e -> ceil(3e/2).
   (2) 45/14, 6/35, 7/5, 147/100, 7/3, 2205 from 2: pure powers 7^k met; check k+12 -> ceil(3(k+12)/2).
   (3) runs and steps of (2) over the first 10^6 steps. */
#include <stdio.h>
#include <stdint.h>
typedef int64_t I;
static int first(int m, I r[][4], I *v){ for(int i=0;i<m;i++){int ok=1;for(int j=0;j<4;j++) if(v[j]+r[i][j]<0){ok=0;break;} if(ok) return i;} return -1; }
int main(void){
  /* vectors over (2,3,5,7) */
  I J[4][4]={{-2,0,-1,2},{-1,2,0,-2},{1,-1,1,-1},{2,0,0,1}};   /* 49/20, 9/98, 10/21, 28 */
  I v[4]={0,0,0,2}; I e[64]; int ne=0; long long t;
  for(t=0;t<1500000000LL && ne<64;t++){ int i=first(4,J,v); if(i<0)break; for(int j=0;j<4;j++)v[j]+=J[i][j];
    if(v[0]==2&&v[1]==0&&v[2]==0){ e[ne++]=v[3]; } }
  int ok=1; for(int i=0;i<ne;i++) if(e[i]%3) ok=0;
  int rec=1; for(int i=0;i+1<ne;i++){ I a=e[i]/3,b=e[i+1]/3; if(b!=(3*a+1)/2) rec=0; }
  printf("(1) 49/20,9/98,10/21,28 from 49: %d numbers 4*7^d in %lld steps; all d divisible by 3: %d; e=d/3:",ne,t,ok);
  for(int i=0;i<ne&&i<16;i++) printf(" %lld",(long long)e[i]/3); printf(" ... %lld; e->ceil(3e/2) throughout: %d\n",(long long)e[ne-1]/3,rec);

  I M[6][4]={{-1,2,1,-1},{1,1,-1,-1},{0,0,-1,1},{-2,1,-2,2},{0,-1,0,1},{0,2,1,2}};
  I w[4]={1,0,0,0}; I k[64]; int nk=0;
  long long runs=0,longest=0,cur=0; int last=-1; long long steps1e6runs=0;
  for(t=0;t<400000000LL && nk<64;t++){ int i=first(6,M,w); if(i<0)break;
    if(i==last) cur++; else { if(cur>longest&&t<=1000000) longest=cur; cur=1; runs++; last=i; }
    if(t==999999) steps1e6runs=runs;
    for(int j=0;j<4;j++)w[j]+=M[i][j];
    if(w[0]==0&&w[1]==0&&w[2]==0) k[nk++]=w[3]; }
  int first_ok=-1, all_ok=1;
  for(int i=0;i+1<nk;i++){ I a=k[i]+12,b=k[i+1]+12; int g=(b==(3*a+1)/2); if(g&&first_ok<0) first_ok=i; if(first_ok>=0&&!g) all_ok=0; }
  printf("(2) 45/14,6/35,7/5,147/100,7/3,2205 from 2: %d pure powers of 7 in %lld steps; k+12:",nk,t);
  for(int i=0;i<nk&&i<12;i++) printf(" %lld",(long long)k[i]+12);
  printf(" ...; m->ceil(3m/2) from index %d on: %d\n",first_ok,all_ok);
  printf("(3) same game, first 10^6 steps: %lld runs (%.3f steps per run), longest run %lld\n",steps1e6runs,1e6/steps1e6runs,longest);
  return 0; }
