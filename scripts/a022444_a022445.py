import sympy as sp
from functools import lru_cache
# ---- brute force: closed self-avoiding walks from (r,0) in strip {0,1,2} x Z
def brute(r, N):
    cnt=[0]*(N+1); cnt[0]=1
    start=(r,0)
    def dfs(p, vis, L):
        if L>=2*N: return
        for d in ((1,0),(-1,0),(0,1),(0,-1)):
            q=(p[0]+d[0],p[1]+d[1])
            if not 0<=q[0]<=2: continue
            if q==start:
                if L+1>=3: cnt[(L+1)//2]+=1 if (L+1)%2==0 else 0
                continue
            if q in vis: continue
            if abs(q[1])+ (L+1) > 2*N: continue
            vis.add(q); dfs(q,vis,L+1); vis.remove(q)
    dfs(start,{start},0)
    return cnt
# ---- transfer matrix
t,u,v,x=sp.symbols('t u v x')
L=['A','B','D']; cells={'A':{'A'},'B':{'B'},'D':{'A','B'}}
def ok(a,b): return len(cells[a]&cells[b])>0
def V0(cl,cr): # vertex on y=0 between columns with cell sets cl,cr
    return 1 if ('A' in cl or 'A' in cr) else 0
def V1(cl,cr): # vertex on y=1: boundary iff not all 4 cells same
    occ=[ 'A' in cl,'B' in cl,'A' in cr,'B' in cr]
    return 1 if (any(occ) and not all(occ)) else 0
E=set()
M=sp.zeros(3,3); s=sp.zeros(1,3); e=sp.zeros(3,1)
for i,a in enumerate(L):
    s[i]=t**(2+len(cells[a]))*u**V0(E,cells[a])*v**V1(E,cells[a])
    e[i]=t**len(cells[a])*u**V0(cells[a],E)*v**V1(cells[a],E)
    for j,b in enumerate(L):
        if ok(a,b):
            M[i,j]=t**(2+len(cells[a]^cells[b]))*u**V0(cells[a],cells[b])*v**V1(cells[a],cells[b])
F=sp.simplify((s*(sp.eye(3)-M).inv()*e)[0])
def gf(var):
    G=sp.diff(F,var).subs({u:1,v:1})
    G=sp.simplify(1+2*G)
    return sp.factor(sp.simplify(G.subs(t,sp.sqrt(x))))
G0=gf(u); G1=gf(v)
print('G0 =',G0); print('G1 =',G1)
C0=(-6*x**7+10*x**6-18*x**5+27*x**4-14*x**3+10*x**2-4*x+1)/((1+x**2)**2*(1-2*x)**2)
C1=(-12*x**7+16*x**6-36*x**5+37*x**4-24*x**3+14*x**2-4*x+1)/((1+x**2)**2*(1-2*x)**2)
print('A022445 identity:',sp.simplify(G0-C0)==0)
print('A022444 identity:',sp.simplify(G1-C1)==0)
oeis5=[1,0,4,10,34,94,222,516,1202,2738,6110,13496,29586,64350,139006,298636,638578,1359754,2884638,6099552,12859730,27040694,56723774,118732340,248034354,517208034,1076694622,2237946376,4645007122]
oeis4=[1,0,8,16,44,112,252,564,1276,2840,6220,13532,29292,63024,134876,287428,610268,1291336,2724204,5731500,12029260,25191008,52646908,109823636,228707004,475533432,987305612,2047088764,4239132716]
ser0=sp.Poly(sp.series(G0,x,0,29).removeO(),x).all_coeffs()[::-1]
ser1=sp.Poly(sp.series(G1,x,0,29).removeO(),x).all_coeffs()[::-1]
print('series vs OEIS:',list(ser0)==oeis5, list(ser1)==oeis4)
N=9
b0=brute(0,N); b1=brute(1,N)
print('brute r=0',b0, b0==oeis5[:N+1]); print('brute r=1',b1,b1==oeis4[:N+1])
