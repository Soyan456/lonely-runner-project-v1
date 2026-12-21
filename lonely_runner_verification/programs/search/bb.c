#include <stdio.h>
#include <stdlib.h>
#include <string.h>
typedef __int128 i128;
static int N; static int K; static int R; static int64_t M;
/* exact first lonely time of V[0..len) with n=N runners */
static int fl(const int64_t *V,int len,int64_t *A,int64_t *B){
  i128 a=0,b=1;
  for(long it=0;it<10000000;it++){int moved=0;
    for(int i=0;i<len;i++){i128 w=V[i],x=a*w,f=x/b,r=x-f*b;
      if(N*r<b){i128 na=(i128)N*f+1,nb=(i128)N*w; if(na*b>a*nb){a=na;b=nb;} moved=1;}
      else if(N*(b-r)<b){i128 na=(i128)N*(f+1)+1,nb=(i128)N*w; if(na*b>a*nb){a=na;b=nb;} moved=1;}
      if(moved){i128 g=a,h=b;while(h){i128 t=g%h;g=h;h=t;}a/=g;b/=g;break;}}
    if(!moved){*A=(int64_t)a;*B=(int64_t)b;return 1;}
    if(2*a>b) return 0;}
  return 0;}
static int64_t bA=0,bB=1; static long leaves=0; static int64_t bestV[64]; static int bestlen;
static char *forb; /* forbidden adds (sibling exclusion) */
static void dfs(int64_t *V,int len,int rho){
  int64_t A,B; if(!fl(V,len,&A,&B)){A=1;B=2;}
  if(rho==0){leaves++; if((i128)A*bB>(i128)bA*B){bA=A;bB=B;memcpy(bestV,V,len*8);bestlen=len;} return;}
  /* completions not covering t0 give exactly t0 (if a non-covering value exists, always true here) */
  if((i128)A*bB>(i128)bA*B){ /* complete with values that leave t0 lonely: T stays exactly t0 */
    int64_t W[64];memcpy(W,V,len*8);int L=len;
    for(int64_t a=K+1;L<len+rho&&a<=M;a++){int dup=0;for(int q=0;q<L;q++)if(W[q]==a)dup=1;if(dup)continue;
      i128 r=((i128)a*A)%B; i128 d=r<B-r?r:B-r; if((i128)N*d<B)continue; W[L++]=a;}
    if(L==len+rho){bA=A;bB=B;memcpy(bestV,W,L*8);bestlen=L;}}
  /* branch: added speed a>K must cover t0=A/B: N*min(aA mod B, B - aA mod B) < B */
  int64_t tried[4096];int nt=0;
  for(int64_t a=K+1;a<=M;a++){ if(forb[a])continue; int dup=0;for(int q=0;q<len;q++)if(V[q]==a){dup=1;break;} if(dup)continue;
    i128 r=((i128)a*A)%B; i128 d=r<B-r?r:B-r; if((i128)N*d>=B)continue;
    V[len]=a; dfs(V,len+1,rho-1); forb[a]=1; tried[nt++]=a; }
  for(int i=0;i<nt;i++)forb[tried[i]]=0;
}
int main(int c,char**v){K=atoi(v[1]);R=atoi(v[2]);M=atoll(v[3]);N=K+1; int need2=c>4?atoi(v[4]):0;
  int part=c>5?atoi(v[5]):0, parts=c>6?atoi(v[6]):1;
  forb=calloc(M+2,1); int idx[16]; long rc=0;
  for(int i=0;i<R;i++)idx[i]=i+1;
  while(1){ int has2=0;for(int i=0;i<R;i++)if(idx[i]==2)has2=1;
    int has4=0;for(int i=0;i<R;i++)if(idx[i]==4)has4=1; if((!need2||has2) && !(need2==2&&has4) && (rc++%parts)==part){ int64_t V[64];int len=0;
      for(int x=1;x<=K;x++){int rm=0;for(int i=0;i<R;i++)if(idx[i]==x)rm=1;if(!rm)V[len++]=x;}
      /* sanity: base set (k-R speeds) */
      dfs(V,len,R);}
    int i=R-1; while(i>=0&&idx[i]==K-R+1+i)i--; if(i<0)break; idx[i]++; for(int j=i+1;j<R;j++)idx[j]=idx[j-1]+1;}
  printf("%lld %lld leaves=%ld set:",(long long)bA,(long long)bB,leaves);
  for(int i=0;i<bestlen;i++)printf(" %lld",(long long)bestV[i]);printf("\n");}
