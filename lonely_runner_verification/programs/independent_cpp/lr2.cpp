// Independent C++ check of the "two-change" lonely-runner claim.
// Exact rationals over __int128 with overflow assertions.
#include <bits/stdc++.h>
using namespace std;
typedef long long ll;
typedef __int128 I;

static void die(const char* m){ fprintf(stderr,"FATAL: %s\n",m); exit(2); }
static I iabs(I x){ return x<0?-x:x; }
static I igcd(I a, I b){ a=iabs(a); b=iabs(b); while(b){ I t=a%b; a=b; b=t;} return a; }
static const I LIM = ((I)1)<<62;

struct R { I p, q; }; // reduced, q>0, |p|,q < 2^62
static R mk(I p, I q){
    if(q==0) die("zero den");
    if(q<0){p=-p;q=-q;}
    I g=igcd(p,q); if(g>1){p/=g;q/=g;}
    if(iabs(p)>=LIM || q>=LIM) die("overflow in rational");
    return {p,q};
}
static bool lt(const R&a,const R&b){ return a.p*b.q < b.p*a.q; }
static bool le(const R&a,const R&b){ return a.p*b.q <= b.p*a.q; }
static bool eqr(const R&a,const R&b){ return a.p==b.p && a.q==b.q; }
static R add(const R&a,const R&b){ return mk(a.p*b.q+b.p*a.q, a.q*b.q); }
static R sub(const R&a,const R&b){ return mk(a.p*b.q-b.p*a.q, a.q*b.q); }
static R mul(const R&a,const R&b){ return mk(a.p*b.p, a.q*b.q); }
static R dv(const R&a,const R&b){ return mk(a.p*b.q, a.q*b.p); }
static R mid(const R&a,const R&b){ return mk(a.p*b.q+b.p*a.q, 2*a.q*b.q); }
static I flo(const R&a){ I f=a.p/a.q; if(a.p%a.q!=0 && a.p<0) f--; return f; }
static string str(I x){ if(x==0) return "0"; bool neg=x<0; if(neg)x=-x; string s; while(x){s+=char('0'+(int)(x%10)); x/=10;} if(neg)s+='-'; reverse(s.begin(),s.end()); return s; }
static string str(const R&a){ return str(a.p)+"/"+str(a.q); }
static double dbl(const R&a){ return (double)a.p/(double)a.q; }

static int N; // number of runners
// lonely: ||t v|| >= 1/N
static inline bool lonely1(const R&t, ll v){
    I r = (t.p * (I)v) % t.q; if(r<0) r+=t.q;
    I d = min(r, t.q-r);
    return (I)N*d >= t.q;
}
static bool lonelyAll(const R&t, const vector<ll>&V){ for(ll v:V) if(!lonely1(t,v)) return false; return true; }

static R Ffun(int n){
    if(n%2) return mk((I)n*n-(n-2), 2*(I)n*n); // 1/2 - (n-2)/(2n^2)
    // 1/2 - (n^2/2 - n - 1)/(n^2 (n-1))
    R half=mk(1,2); R s=mk((I)n*n/2 - n - 1, (I)n*n*(n-1)); return sub(half,s);
}
static R Efun(int n){ if(n%2) return mk(1,2*n); return mk(n-2, 2*(I)n*(n-1)); }

struct Comp { R a,b; }; // closed [a,b], a<=b

// breakpoints of speed v inside [lo,hi]: (N m +- 1)/(N v)
static void addBreaks(ll v, const R&lo, const R&hi, vector<R>&out){
    // m from floor(lo*v)-1 to floor(hi*v)+1
    I m0 = flo(mul(lo, mk(v,1))) - 1, m1 = flo(mul(hi, mk(v,1))) + 1;
    for(I m=m0;m<=m1;m++) for(int s=-1;s<=1;s+=2){
        R x = mk((I)N*m+s, (I)N*v);
        if(le(lo,x) && le(x,hi)) out.push_back(x);
    }
}
// Sweep: lonely set of speeds W intersected with closed [lo,hi], given that
// breakpoints of W within [lo,hi] are the only places loneliness changes.
// 'known' speeds are assumed lonely already on [lo,hi] (not tested).
static void sweep(const vector<ll>&W, const R&lo, const R&hi, vector<Comp>&out){
    vector<R> B; B.push_back(lo); B.push_back(hi);
    for(ll v:W) addBreaks(v,lo,hi,B);
    sort(B.begin(),B.end(),lt);
    B.erase(unique(B.begin(),B.end(),eqr),B.end());
    // atoms: point B[0], open (B0,B1), point B1, ...
    bool in=false; R st{0,1};
    for(size_t i=0;i<B.size();i++){
        bool pl = lonelyAll(B[i],W);
        if(!in && pl){ in=true; st=B[i]; }
        if(in && !pl) die("closedness violated (point)");
        if(i+1<B.size()){
            bool ol = lonelyAll(mid(B[i],B[i+1]),W);
            if(in && !ol){ out.push_back({st,B[i]}); in=false; }
            else if(!in && ol) die("closedness violated (open)");
        }
    }
    if(in) out.push_back({st,B.back()});
}
// full lonely set of W on (0,F]
static void lonelySet(const vector<ll>&W, const R&F, vector<Comp>&out){
    // start just at smallest breakpoint region: (0, 1/(N*maxv)) is non-lonely; use lo = 1/(N*maxW)
    ll mx=*max_element(W.begin(),W.end());
    sweep(W, mk(1,(I)N*mx), F, out);
}

// jump computation of T(V): smallest t in (0,1) lonely; returns false if none
static bool Tjump(const vector<ll>&V, R&T){
    R t=mk(0,1); R one=mk(1,1);
    while(true){
        bool moved=false;
        for(ll v:V){
            I x=t.p*(I)v; I f=x/t.q; I r=x-f*t.q;
            R nt;
            if((I)N*r < t.q) nt=mk((I)N*f+1,(I)N*v);
            else if((I)N*(t.q-r) < t.q) nt=mk((I)N*(f+1)+1,(I)N*v);
            else continue;
            if(!lt(t,nt)) die("jump not increasing");
            t=nt; moved=true;
            if(!lt(t,one)) return false;
        }
        if(!moved){ T=t; return true; }
    }
}

// does b make every component of U non-lonely?
static bool covers(ll b, const vector<Comp>&U){
    for(const Comp&c:U){
        // largest m with m - 1/N < b*p  <=> m < b p + 1/N
        R x = add(mul(c.a,mk(b,1)), mk(1,N));
        I m = flo(x); if(x.p % x.q == 0) m--; // strict
        // need b*q < m + 1/N
        R y = mul(c.b, mk(b,1));
        if(!lt(y, add(mk(m,1), mk(1,N)))) return false;
        // also m - 1/N < b p holds by construction
    }
    return true;
}

static FILE* LOG;
static void logf_(const char* fmt, ...){
    va_list ap; va_start(ap,fmt); vprintf(fmt,ap); va_end(ap);
    va_start(ap,fmt); vfprintf(LOG,fmt,ap); va_end(ap); fflush(LOG); fflush(stdout);
}

int main(int argc,char**argv){
    if(argc<3){ fprintf(stderr,"usage: lr2 nlo nhi [logfile] [crosscheck_every]\n"); return 1; }
    if(string(argv[1])=="brute"){ // brute n bmax : all j, a<=Abound, a<b<=bmax via jump
        N=atoi(argv[2]); ll bmax=atoll(argv[3]); int k=N-1; R F=Ffun(N), E=Efun(N), ell=sub(F,sub(mk(1,2),E));
        ll Abound=(ll)flo(dv(mk(4,1), mul(ell, mk(N-4,1)))); if(argc>4) Abound=atoll(argv[4]);
        long cnt=0;
        for(int j=1;j<=k;j++){ if(j==2) continue; for(ll a=k+1;a<=Abound;a++) for(ll b=a+1;b<=bmax;b++){
            vector<ll> V; for(int v=1;v<=k;v++) if(v!=2&&v!=j) V.push_back(v); V.push_back(a); V.push_back(b);
            R T; bool ok=Tjump(V,T); cnt++;
            if(!ok || lt(F,T)) printf("brute n=%d j=%d a=%lld b=%lld T=%s\n",N,j,a,b,ok?str(T).c_str():"none");
        }}
        printf("brute n=%d Abound=%lld bmax=%lld checked=%ld\n",N,Abound,bmax,cnt); return 0; }
    int nlo=atoi(argv[1]), nhi=atoi(argv[2]);
    const char* lf = argc>3?argv[3]:"/home/claude/dev2/indep_check/log.txt";
    long xcEvery = argc>4?atol(argv[4]):0; // full-sweep cross-check every xcEvery (j,a) pairs (0=never, 1=all)
    LOG=fopen(lf,"a");
    for(int n=nlo;n<=nhi;n++){
        N=n; int k=n-1;
        auto t0=chrono::steady_clock::now();
        R F=Ffun(n), E=Efun(n), lo=sub(mk(1,2),E), ell=sub(F,lo);
        // step1 sanity: 1/2 - 1/(2n) < F
        if(!lt(mk((I)n-1,2*(I)n),F)) die("step1 inequality fails");
        R Ab = dv(mk(4,1), mul(ell, mk(n-4,1)));
        ll Abound = (ll)flo(Ab);
        long pairs=0, pointOnly=0, emptyU=0, xchecks=0; ll maxBbound=0; long bcands=0;
        vector<string> cex; vector<string> notes;
        for(int j=1;j<=k;j++){ if(j==2) continue;
            vector<ll> C; for(int v=1;v<=k;v++) if(v!=2&&v!=j) C.push_back(v);
            // step 2: I0 = [lo,F] lonely for C (direct check: no open non-lonely interval meets I0)
            for(ll v:C){
                I m0=flo(mul(lo,mk(v,1)))-1, m1=flo(mul(F,mk(v,1)))+1;
                for(I m=m0;m<=m1;m++){
                    R L1=mk((I)N*m-1,(I)N*v), R1=mk((I)N*m+1,(I)N*v);
                    if(lt(L1,F) && lt(lo,R1)){ char buf[200]; snprintf(buf,200,"STEP2 FAILS n=%d j=%d v=%lld",n,j,v); die(buf);}
                }
            }
            vector<Comp> LC; lonelySet(C,F,LC);
            for(ll a=k+1;a<=Abound;a++){
                pairs++;
                vector<Comp> U; vector<ll> Wa{a};
                for(const Comp&c:LC){
                    if(eqr(c.a,c.b)){ if(lonely1(c.a,a)) U.push_back(c); }
                    else sweep(Wa,c.a,c.b,U);
                }
                if(xcEvery>0 && pairs%xcEvery==0){
                    xchecks++;
                    vector<ll> CA=C; CA.push_back(a); vector<Comp> U2; lonelySet(CA,F,U2);
                    bool same=U2.size()==U.size();
                    for(size_t i=0;same&&i<U.size();i++) same=eqr(U[i].a,U2[i].a)&&eqr(U[i].b,U2[i].b);
                    if(!same){ char buf[200]; snprintf(buf,200,"cross-check mismatch n=%d j=%d a=%lld",n,j,a); die(buf);}
                }
                if(U.empty()){ emptyU++; char buf[200]; snprintf(buf,200,"EMPTY-U j=%d a=%lld (infinite family!)",j,a); notes.push_back(buf); continue; }
                // longest component
                size_t bi=0; R Lmax=mk(0,1);
                for(size_t i=0;i<U.size();i++){ R l=sub(U[i].b,U[i].a); if(lt(Lmax,l)){Lmax=l;bi=i;} }
                vector<ll> found;
                if(Lmax.p==0){
                    pointOnly++;
                    // b covers point p/q iff ||b p/q||<1/N : periodic mod q. enumerate mod lcm.
                    I lcm=1; for(auto&c:U){ lcm = lcm/igcd(lcm,c.a.q)*c.a.q; if(lcm>(I)2000000000) break; }
                    char buf[300]; snprintf(buf,300,"POINT-ONLY j=%d a=%lld npts=%zu lcm=%s",j,a,U.size(),str(lcm).c_str());
                    if(lcm>(I)2000000000){ notes.push_back(string(buf)+" LCM TOO BIG - UNRESOLVED"); continue; }
                    vector<ll> res;
                    for(ll r=0;r<(ll)lcm;r++) if(covers(r,U)) res.push_back(r);
                    string s=string(buf)+" residues_covering="+to_string(res.size());
                    notes.push_back(s);
                    for(ll r:res){ // infinite family; record smallest b>a in class
                        ll b=r; while(b<=a) b+=(ll)lcm; found.push_back(b);
                        cex.push_back("FAMILY j="+to_string(j)+" a="+to_string(a)+" b=="+to_string(r)+" mod "+str(lcm));
                    }
                } else {
                    // b < 2/(N L)
                    R bb = dv(mk(2,1), mul(mk(N,1),Lmax)); ll bmax=(ll)flo(bb); if(bb.p%bb.q==0) bmax--;
                    maxBbound=max(maxBbound,bmax);
                    const Comp&c=U[bi];
                    // windows: b in ((Nm-1)/(N p), (Nm+1)/(N q))
                    for(I m=1;;m++){
                        R wl=mk((I)N*m-1,(I)N*c.a.p*1); wl=mul(wl,mk(c.a.q,1)); // (Nm-1)/(N p) = (Nm-1) q_p /(N p_p)
                        R wr=mk((I)N*m+1,(I)N*c.b.p); wr=mul(wr,mk(c.b.q,1));
                        if(!lt(wl,wr)) break;
                        I blo=flo(wl)+1; I bhi=flo(wr); if(wr.p%wr.q==0) bhi--;
                        if(blo<=a) blo=a+1;
                        if(bhi>bmax) die("b above bound");
                        for(I b=blo;b<=bhi;b++){ bcands++; if(covers((ll)b,U)) found.push_back((ll)b); }
                    }
                }
                for(ll b:found){
                    vector<ll> V=C; V.push_back(a); V.push_back(b);
                    R T; bool ok=Tjump(V,T);
                    string vs="("; for(size_t i=0;i<V.size();i++){ vs+=to_string(V[i]); if(i+1<V.size()) vs+=","; } vs+=")";
                    string s="CEX j="+to_string(j)+" a="+to_string(a)+" b="+to_string(b)+" V="+vs+" T="+(ok?str(T)+" ("+to_string(dbl(T))+")":string("none"))+" F="+str(F)+(ok&&le(T,F)?" !!JUMP SAYS T<=F (MISMATCH)":" confirmed T>F");
                    cex.push_back(s);
                }
            }
        }
        double secs=chrono::duration<double>(chrono::steady_clock::now()-t0).count();
        logf_("n=%d F=%s ell=%s a_bound=%lld pairs=%ld point_only=%ld emptyU=%ld max_b_bound=%lld b_cands=%ld xchecks=%ld counterexamples=%zu time=%.1fs\n",
              n,str(F).c_str(),str(ell).c_str(),Abound,pairs,pointOnly,emptyU,maxBbound,bcands,xchecks,cex.size(),secs);
        for(auto&s:notes) logf_("   note n=%d %s\n",n,s.c_str());
        for(auto&s:cex) logf_("   n=%d %s\n",n,s.c_str());
    }
}
