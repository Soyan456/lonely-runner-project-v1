# Exact check: no two-change set (remove 2 and j, add a<b, both > k) has first lonely time > F(n).
import sys
from fractions import Fraction as Fr
from math import floor, gcd
def Fm(n): return Fr(1,2)-Fr(n-2,2*n*n) if n%2 else Fr(1,2)-Fr(n*n//2-n-1,n*n*(n-1))
def E(n):  return Fr(1,2*n) if n%2 else Fr(n-2,2*n*(n-1))
def lonely_pt(t,V,n): return all(n*min((t*v)%1,1-(t*v)%1)>=1 for v in V)
def lonely_set(V,n,lo,hi):
    pts={lo,hi}
    for v in V:
        for m in range(0,v+1):
            for e in (Fr(1,n),Fr(-1,n)):
                t=(m+e)/v
                if lo<=t<=hi: pts.add(t)
    pts=sorted(pts); out=[]
    for x,y in zip(pts,pts[1:]):
        if lonely_pt((x+y)/2,V,n):
            if out and out[-1][1]==x: out[-1][1]=y
            else: out.append([x,y])
    for x in pts:  # isolated lonely points
        if lonely_pt(x,V,n) and not any(a<=x<=b for a,b in out): out.append([x,x])
    return sorted(out)
def subtract_bad(ivs,a,n):
    """remove open windows ((m-1/n)/a,(m+1/n)/a) from closed intervals"""
    res=[]
    for p,q in ivs:
        cur=[[p,q]]
        m0=floor(p*a)-1; m1=floor(q*a)+2
        for m in range(m0,m1+1):
            lo,hi=(m-Fr(1,n))/a,(m+Fr(1,n))/a
            nxt=[]
            for x,y in cur:
                if hi<=x or lo>=y: nxt.append([x,y]); continue
                if x<=lo: nxt.append([x,lo])   # lo itself is not in the open window
                if hi<=y: nxt.append([hi,y])
            cur=nxt
        res+=cur
    return res
def kills(b,iv,n):
    p,q=iv
    if b*(q-p)*n>=2: return False
    m=round(b*(p+q)/2)
    return n*(b*p-m)>-1 and n*(b*q-m)<1
def check(n,verbose=False):
    k=n-1; F=Fm(n); ell=F-(Fr(1,2)-E(n))
    A=floor(Fr(4)/(ell*(n-4)))
    worst=[]; bad=[]
    for j in [1]+list(range(3,n)):
        C=[v for v in range(1,n) if v not in (2,j)]
        LC=lonely_set(C,n,Fr(0),F)
        assert any(x<=Fr(1,2)-E(n) and F<=y for x,y in LC), (n,j)   # I0 inside lonely set of C
        for a in range(k+1,A+1):
            U=subtract_bad(LC,a,n)
            assert U, (n,j,a)
            L=max(y-x for x,y in U)
            if L>0:
                Bmax=floor(Fr(2)/(n*L))
                cand=[b for b in range(a+1,Bmax+1) if all(kills(b,iv,n) for iv in U)]
            else:
                qs=[x.denominator for x,y in U]; per=1
                for q in qs: per=per*q//gcd(per,q)
                if per>5*10**6: print("PERIOD TOO BIG",n,j,a,per); bad.append((j,a,'period')); continue
                cand=[b for b in range(a+1,a+per+1) if all(kills(b,iv,n) for iv in U)]
                worst.append(per)
            if cand: bad.append((j,a,cand[:5]))
    return A,bad,(max(worst) if worst else 0)
for n in range(int(sys.argv[1]),int(sys.argv[2])+1):
    A,bad,per=check(n)
    print(f"n={n} smaller added speed bound a<={A}  points-only max period={per}  counterexamples={bad if bad else 'none'}",flush=True)
