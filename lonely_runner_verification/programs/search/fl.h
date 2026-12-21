#include <stdint.h>
typedef __int128 i128;
/* exact first lonely time: smallest t in (0,1) with ||t w|| >= 1/n for all w.
   t = A/B. Jump algorithm: if some runner w is not lonely at t, move t to the
   start of its next lonely interval. Returns 0 if none found below 1 (never). */
static int first_lonely(const int64_t *V,int k,int64_t *A,int64_t *B){
  int n=k+1; i128 a=1,b=(i128)n*V[0]; /* start just at 1/(n v0)-ish: use t=0 handled by jump */
  a=0;b=1;
  for(int it=0;it<1000000;it++){
    int moved=0;
    for(int i=0;i<k;i++){
      i128 w=V[i]; i128 x=a*w; i128 fl=x/b; i128 r=x-fl*b; /* frac = r/b */
      /* lonely iff n*r>=b and n*(b-r)>=b */
      if(n*r<b){ i128 na=(i128)n*fl+1, nb=(i128)n*w; /* t'=na/nb */
        if(na*b>a*nb){a=na;b=nb;} moved=1; }
      else if(n*(b-r)<b){ i128 na=(i128)n*(fl+1)+1, nb=(i128)n*w;
        if(na*b>a*nb){a=na;b=nb;} moved=1; }
      if(moved){ /* reduce */ i128 g=a,h=b; while(h){i128 t=g%h;g=h;h=t;} a/=g;b/=g; break; }
    }
    if(!moved){*A=(int64_t)a;*B=(int64_t)b;return 1;}
    if(2*a>b) return 0;
  }
  return 0;
}
