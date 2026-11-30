"""Round 7 Generation B, Lens L5: checks behind genB_resurrection_L5.md.

Read-only. Imports nothing from the repository. Run with
    /Users/ali/workspace/iampat/proofs/pitower/.venv/bin/python genB_checks_L5.py
Sections: (1) Claim 1 of kill_L5.md; (2) Claim 3 in regular and singular charts;
(3) Section 4.3 numbers; (4) inverse-series radius estimate; (5) ramified primes.
Evidence class: numerical (exact rational arithmetic, finite ranges).
"""
print("== (1) Claim 1: factorial divisibility and the mod-p threshold ==")
# Independent check of kill_L5 Claim 1 (own recurrence, no repo import)
from math import comb, factorial, gcd
M = 140
def tree_counts(K, M):
    # t[k][m], t[0][m] = delta_{m,1}; t_{k+1,m} = m F_k(m-1); F_k = exp(T_k) EGF coefficients
    t = [[0]*(M+1) for _ in range(K+1)]
    t[0][1] = 1
    for k in range(K):
        F = [0]*(M+1); F[0] = 1
        for n in range(1, M+1):
            F[n] = sum(comb(n-1, j-1)*t[k][j]*F[n-j] for j in range(1, n+1))
        for m in range(1, M+1):
            t[k+1][m] = m*F[m-1]
    return t
K = 14
t = tree_counts(K, M)
assert t[4][1:8] == [1,2,9,64,625,7056,89929]
# (a) h! | e_{h,m}
bad = [(h,m) for h in range(1,K+1) for m in range(1,M+1) if (t[h][m]-t[h-1][m]) % factorial(h)]
print("h!|e_{h,m} failures:", bad[:5], len(bad))
# gcd over m of e_{h,m}
for h in range(1, 11):
    g = 0
    for m in range(1, M+1):
        g = gcd(g, t[h][m]-t[h-1][m])
    print(h, g == factorial(h), g // factorial(h))
# (b) (k+1)! | m^{m-1} - t_{k,m}
bad = [(k,m) for k in range(0,K+1) for m in range(1,M+1) if (m**(m-1)-t[k][m]) % factorial(k+1)]
print("(k+1)! failures:", bad[:5], len(bad))
# is (k+1)! sharp? gcd_m (m^{m-1}-t_{k,m})
for k in range(0, 9):
    g = 0
    for m in range(1, M+1):
        g = gcd(g, m**(m-1)-t[k][m])
    print("k",k,"gcd/(k+1)! =", g//factorial(k+1), g % factorial(k+1))
# (c) t_{p-2,pN+p-1} == -(-2)^N mod p
for p in [3,5,7,11,13]:
    bad = []
    N = 0
    while p*N+p-1 <= M:
        m = p*N+p-1
        if (t[p-2][m] + pow(-2, N, p)) % p: bad.append(N)
        N += 1
    # other residues: t_{p-2,m} == m^{m-1}
    bad2 = [m for m in range(1, M+1) if m % p != p-1 and (t[p-2][m]-m**(m-1)) % p]
    # iff
    bad3 = [m for m in range(1, M+1) if ((t[p-2][m] % p == 0) != (m % p == 0))]
    print(p, "N-fail", bad, "other-fail", bad2, "iff-fail", bad3, "Ns", N)
# threshold: k>=p-1 => t == m^{m-1} mod p ; and k=p-3 failure at m=p-1
for p in [2,3,5,7,11,13]:
    bad = [(k,m) for k in range(p-1, K+1) for m in range(1,M+1) if (t[k][m]-m**(m-1)) % p]
    print(p, "k>=p-1 fail", len(bad), "| k=p-3,m=p-1 divisible:", (t[p-3][p-1] % p == 0) if p>=5 else None)
# p=2: iff for k>=1
print("p=2 iff fails:", [(k,m) for k in range(1,K+1) for m in range(1,M+1) if ((t[k][m]%2==0) != (m%2==0))][:5])
# full iff table: for each p, which k have exceptions (m<=M)
for p in [3,5,7,11,13]:
    print(p, {k: [m for m in range(1,M+1) if ((t[k][m]%p==0) != (m%p==0))][:6] for k in range(1, min(K,p+1)+1)})

print("== (2) Claim 3: denominators, regular and singular charts ==")
# Claim 3: exact rational power series; regular and singular charts
from fractions import Fraction as Fr
from math import log, factorial
NMAX = 40
def mul(a,b,n=NMAX):
    c=[Fr(0)]*(n+1)
    for i,x in enumerate(a):
        if x:
            for j,y in enumerate(b[:n+1-i]):
                if y: c[i+j]+=x*y
    return c
def sexp(f,n=NMAX):  # exp of series with f[0]=0: g' = f' g
    g=[Fr(0)]*(n+1); g[0]=Fr(1)
    for m in range(1,n+1):
        g[m]=sum(k*f[k]*g[m-k] for k in range(1,m+1))/m
    return g
def slog1p(n=NMAX): return [Fr(0)]+[Fr((-1)**(k+1),k) for k in range(1,n+1)]
def comp(f,g,n=NMAX): # f(g), g[0]=0
    r=[Fr(0)]*(n+1); pw=[Fr(1)]+[Fr(0)]*n
    for k in range(n+1):
        if f[k]:
            for i in range(n+1): r[i]+=f[k]*pw[i]
        pw=mul(pw,g,n)
    return r
def vp(q,p):
    if q==0: return 10**9
    v=0; a,b=q.numerator,q.denominator
    while a%p==0: a//=p; v+=1
    while b%p==0: b//=p; v-=1
    return v
u=[Fr(0),Fr(1)]+[Fr(0)]*(NMAX-1)
geo=[Fr(0)]+[Fr(1)]*NMAX             # u/(1-u)
def powu(k): 
    r=[Fr(0)]*(NMAX+1); r[k]=Fr(1); return r
charts={
 "u":(u,1), "log(1+u)":(slog1p(),1), "u/(1-u)":(geo,1),
 "u^2":(powu(2),2), "u^2/(1-u)":(mul(powu(1),geo),2), "u^2+u^3":([a+b for a,b in zip(powu(2),powu(3))],2),
 "u^3/(1-u)":(mul(powu(2),geo),3), "log(1+u^2)":(comp(slog1p(),powu(2)),2), "(log(1+u))^2":(mul(slog1p(),slog1p()),2),
}
for name,(psi,k) in charts.items():
    F2=sexp(psi); F3=sexp(mul(psi,F2))
    row=[]
    for p in [2,3,5,7]:
        if p*k+k>NMAX: continue
        deg=k*(p+1)
        mv=min(min(vp(F2[m],p),vp(F3[m],p)) for m in range(1,deg+1))
        # slope: max over m<=NMAX of -v/m for both
        sl=max(max(-vp(F2[m],p)/m for m in range(1,NMAX+1) if F2[m]), max(-vp(F3[m],p)/m for m in range(1,NMAX+1) if F3[m]))
        row.append((p, "p|k" if k%p==0 else "", mv, round(sl,3), round(1/(k*(p+1)),3)))
    den=1
    from math import lcm
    for m in range(1,NMAX+1): den=lcm(den,F2[m].denominator,F3[m].denominator)
    print(f"{name:14s} ord={k}", row, "logD/(n log n)=%.3f"%(log(den)/(NMAX*log(NMAX))), "log n!/(n log n)=%.3f"%(log(factorial(NMAX))/(NMAX*log(NMAX))))

print("== (3) Section 4.3: critical points and inverse series ==")
from mpmath import mp, mpf, exp, findroot, diff, log, pi
mp.dps = 40
T1=lambda s: s*exp(s); T2=lambda s: s*exp(T1(s)); T3=lambda s: s*exp(T2(s)); T4=lambda s: s*exp(T3(s))
# critical point of T3 (=> of ^4(e^s)=exp(T3))
g3=lambda s: diff(T3,s)
sc=findroot(g3,-1.3); print("s_c(T3')=",sc, " v_c=",exp(T3(sc))-1)
# monotone on (s_c,0)?  sign of T3' on grid
print("T3'>0 on (s_c,0):", all(g3(sc+(0-sc)*j/200)>0 for j in range(1,200)))
# critical points of T4 on negative real axis
g4=lambda s: diff(T4,s)
import mpmath
xs=[mpf(-j)/100 for j in range(1,1500)]
sg=[g4(x)>0 for x in xs]
ch=[xs[j] for j in range(1,len(xs)) if sg[j]!=sg[j-1]]
print("sign changes of T4' on (-15,0):", ch[:5])
for c in ch[:2]:
    r=findroot(g4,c); print(" root",r," T4=",T4(r))
print("log pi =", log(pi))
# S_4 = inverse of T_4, exact, denominators
from fractions import Fraction as Fr
from math import factorial, comb
N=13
def tree(K,M):
    t=[[0]*(M+1) for _ in range(K+1)]; t[0][1]=1
    for k in range(K):
        F=[0]*(M+1); F[0]=1
        for n in range(1,M+1): F[n]=sum(comb(n-1,j-1)*t[k][j]*F[n-j] for j in range(1,n+1))
        for m in range(1,M+1): t[k+1][m]=m*F[m-1]
    return t
t=tree(4,N)
f=[Fr(0)]+[Fr(t[4][m],factorial(m)) for m in range(1,N+1)]
def mul(a,b):
    c=[Fr(0)]*(N+1)
    for i,x in enumerate(a):
        if x:
            for j,y in enumerate(b[:N+1-i]):
                if y: c[i+j]+=x*y
    return c
# Lagrange inversion: [y^n] S = (1/n)[s^{n-1}] (s/f)^n
q=[f[m+1] for m in range(N)]+[Fr(0)]  # f/s
inv=[Fr(0)]*(N+1); inv[0]=1/q[0]
for m in range(1,N+1): inv[m]=-sum(q[k]*inv[m-k] for k in range(1,m+1))/q[0]
S=[Fr(0)]*(N+1); pw=[Fr(1)]+[Fr(0)]*N
for n in range(1,N+1):
    pw=mul(pw,inv); S[n]=pw[n-1]/n
print("denoms of S_4:", [S[n].denominator for n in range(1,N+1)])
print("(m-1)!      :", [factorial(n-1) for n in range(1,N+1)])
print("Hurwitz ints n![y^n]S_4:", [S[n]*factorial(n) for n in range(1,9)])
print("y e^{-y} Hurwitz      :", [(-n)**(n-1) if False else n*(-1)**(n-1) for n in range(1,9)])
print("cong mod 120:", all((S[n]*factorial(n)-n*(-1)**(n-1))%120==0 for n in range(1,N+1)))

print("== (4) complex critical points of T_4 and radius estimate of its inverse ==")
import cmath, math
T1=lambda s: s*cmath.exp(s); T2=lambda s: s*cmath.exp(T1(s)); T3=lambda s: s*cmath.exp(T2(s)); T4=lambda s: s*cmath.exp(T3(s))
dT1=lambda s: cmath.exp(s)*(1+s)
dT2=lambda s: cmath.exp(T1(s))*(1+s*dT1(s))
dT3=lambda s: cmath.exp(T2(s))*(1+s*dT2(s))
h=lambda s: 1+s*dT3(s)       # T4' = exp(T3) * h
def ok(s): return s.real<1.0 and abs(s)<5
roots=[]
for a in [x/5 for x in range(-20,5)]:
    for b in [y/5 for y in range(0,21)]:
        s=complex(a,b)
        try:
            for _ in range(80):
                if not ok(s): break
                e=1e-6; d=(h(s+e)-h(s-e))/(2*e)
                if d==0: break
                s2=s-h(s)/d
                if abs(s2-s)<1e-13: s=s2; break
                s=s2
            if ok(s) and abs(h(s))<1e-8:
                key=(round(s.real,6),round(abs(s.imag),6))
                if key not in roots: roots.append(key)
        except OverflowError: pass
res=sorted((abs(T4(complex(a,b))),a,b) for a,b in roots)
for yc,a,b in res[:8]: print("crit s=%.6f%+.6fi  |s|=%.4f |T4(s)|=%.6f"%(a,b,abs(complex(a,b)),yc))
from fractions import Fraction as Fr
from math import comb, factorial, log, exp
N=60
t=[[0]*(N+2) for _ in range(5)]; t[0][1]=1
for k in range(4):
    F=[0]*(N+2); F[0]=1
    for n in range(1,N+2): F[n]=sum(comb(n-1,j-1)*t[k][j]*F[n-j] for j in range(1,n+1))
    for m in range(1,N+2): t[k+1][m]=m*F[m-1]
q=[Fr(t[4][m+1],factorial(m+1)) for m in range(N+1)]
inv=[Fr(0)]*(N+1); inv[0]=Fr(1)
for m in range(1,N+1): inv[m]=-sum(q[k]*inv[m-k] for k in range(1,m+1))
def mul(a,b):
    c=[Fr(0)]*(N+1)
    for i,x in enumerate(a):
        if x:
            for j,y in enumerate(b[:N+1-i]):
                if y: c[i+j]+=x*y
    return c
S=[Fr(0)]*(N+1); pw=[Fr(1)]+[Fr(0)]*N
def lg(fr): return log(abs(fr.numerator))-log(fr.denominator)
for n in range(1,N+1):
    pw=mul(pw,inv); S[n]=pw[n-1]/n
for n in [20,30,40,50,60]:
    print(n, "|S_n|^(-1/n)=%.5f"%exp(-lg(S[n])/n), "|S_{n-1}/S_n|=%.5f"%exp(lg(S[n-1])-lg(S[n])))

print("== (5) ramified primes: finite-degree lemma over Q(sqrt d) ==")
# Ramified-prime check of the finite-degree lemma: coefficients in Q(sqrt(d)), prime p | d ramified.
from fractions import Fraction as Fr
class Q2:  # a + b*sqrt(d)
    d=2
    def __init__(s,a=0,b=0): s.a=Fr(a); s.b=Fr(b)
    def __add__(s,o): o=o if isinstance(o,Q2) else Q2(o); return Q2(s.a+o.a,s.b+o.b)
    __radd__=__add__
    def __mul__(s,o): o=o if isinstance(o,Q2) else Q2(o); return Q2(s.a*o.a+Q2.d*s.b*o.b, s.a*o.b+s.b*o.a)
    __rmul__=__mul__
    def scale(s,q): return Q2(s.a*q,s.b*q)
def vp(q,p):
    if q==0: return 10**9
    v=0;a,b=q.numerator,q.denominator
    while a%p==0:a//=p;v+=1
    while b%p==0:b//=p;v-=1
    return v
def val(x,p): return min(vp(x.a,p), vp(x.b,p)+Fr(1,2))   # p | d, sqrt(d) uniformizer
def run(d,p,psi,N):
    Q2.d=d
    def mul(a,b):
        c=[Q2() for _ in range(N+1)]
        for i in range(N+1):
            for j in range(N+1-i): c[i+j]=c[i+j]+a[i]*b[j]
        return c
    def sexp(f):
        g=[Q2() for _ in range(N+1)]; g[0]=Q2(1)
        for m in range(1,N+1):
            acc=Q2()
            for k in range(1,m+1): acc=acc+(f[k]*g[m-k]).scale(k)
            g[m]=acc.scale(Fr(1,m))
        return g
    F2=sexp(psi); F3=sexp(mul(psi,F2))
    worst=min(min(val(F2[m],p),val(F3[m],p)) for m in range(1,p+2))
    slope=max(max(-val(F2[m],p)/m for m in range(1,N+1)), max(-val(F3[m],p)/m for m in range(1,N+1)))
    return worst, float(slope), 1/(p+1)
N=24
z=lambda: [Q2() for _ in range(N+1)]
for d,p in [(2,2),(3,3),(5,5),(6,3)]:
    psi=z(); psi[1]=Q2(1); psi[2]=Q2(0,1)          # u + sqrt(d) u^2
    print("Q(sqrt%d), p=%d, psi=u+sqrt(d)u^2:"%(d,p), run(d,p,psi,N))
    psi=z(); psi[1]=Q2(1,1) if (1-d)%p else Q2(2,1); psi[3]=Q2(0,Fr(1,1))   # unit c1 (norm prime to p)
    print("   psi=(unit)u+sqrt(d)u^3:", run(d,p,psi,N))
