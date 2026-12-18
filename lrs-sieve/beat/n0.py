"""Equal-amplitude (beat) reduction for the 40 UNKNOWN instances of DOAM-4851.
u(n)=n+2Re(c z^n)+2Re(d w^n), |c|=|d|=A, |z|=|w|=R.
u(n)=0, n>=1  =>  |1+k1 g1^n| * |1+k2 g2^n| = n/(A R^n),
 g1=zw/R^2, k1=cd/A^2, g2=z conj(w)/R^2, k2=c conj(d)/A^2.
min factor <= sqrt(n/(A R^n)); |1+k g^n| >= (2/pi)|Lam|,
Lam = n Log g + Log(-k) - 2k' Log(-1), three logs, B<=n+2.
Matveev (2000, Thm 2.1, complex case chi=2, D=2) lower bound for log|Lam|.
"""
import sys, json, math
from fractions import Fraction as F
sys.path.insert(0,'../../benchmark')
from dataset_doam4851 import load
import sympy as sp
def gm(a,b): return (a[0]*b[0]-a[1]*b[1], a[0]*b[1]+a[1]*b[0])
def cj(a): return (a[0],-a[1])
def nrm(a): return a[0]**2+a[1]**2
def h_unit(num, den):
    """absolute log height of (num[0]+num[1] i)/den, |.|=1"""
    x=sp.Rational(num[0],den)+sp.I*sp.Rational(num[1],den)
    t=sp.symbols('t'); P=sp.Poly(sp.minimal_polynomial(x,t),t)
    c=P.all_coeffs(); g=sp.gcd_list(c); c=[ci/g for ci in c]
    return math.log(abs(int(c[0])))/P.degree(), P.degree(), [int(v) for v in c]
def matveev(As, D=2, chi=2):
    n=len(As)
    C=16/(math.factorial(n)*chi)*math.e**n*(2*n+1+2*chi)*(n+2)*(4*n+4)**(n+1)*(math.e*n/2)**chi
    return C*D*D*math.prod(As)*math.log(math.e*D)   # times log(e B)
out=[]
for d in load():
    (c,z),(dd,w)=d['terms']
    if nrm(c)!=nrm(dd) or d['doam']!='UNKNOWN': continue
    A2=nrm(c); A=math.sqrt(A2); R2=nrm(z); assert R2==nrm(w); R=math.sqrt(R2)
    rec=dict(id=d['id'],c=c,z=z,d=dd,w=w,A2=A2,R2=R2)
    worst=0
    for tag,g,k in (('plus',gm(z,w),gm(c,dd)),('minus',gm(z,cj(w)),gm(c,cj(dd)))):
        hg,dg,Pg=h_unit(g,R2); mk=(-k[0],-k[1]); hk,dk,Pk=h_unit(mk,A2)
        assert dg==2, ('g rational -> root of unity?',g)
        Ag=max(2*hg,math.pi,0.16); Ak=max(2*hk,math.pi,0.16); Am1=math.pi
        Cm=matveev([Ag,Ak,Am1])
        # find N0: smallest n0 s.t. for all n>=n0: lower(n) > upper(n)
        # lower: log|Lam| > -Cm*log(e(n+2)); upper: log|Lam| <= log(pi/2)+0.5(log n - log A - n log R)
        Bf=max(Ag,Ak,Am1)/min(Ag,Ak,Am1)
        f=lambda n: -Cm*math.log(math.e*(n+2)*Bf) - (math.log(math.pi/2)+0.5*(math.log(n)-math.log(A)-n*math.log(R)))
        lo,hi=1.0,1e40
        assert f(hi)>0
        for _ in range(300):
            mid=math.sqrt(lo*hi)
            if f(mid)>0: hi=mid
            else: lo=mid
        rec[tag]=dict(Bfactor=Bf,g=g,minpoly_g=Pg,h_g=hg,k=mk,minpoly_k=Pk,h_k=hk,Cm=Cm,N0=hi)
        worst=max(worst,hi)
    rec['N0']=worst; out.append(rec)
print(len(out)); print(max(r['N0'] for r in out), min(r['N0'] for r in out))
print(json.dumps(out[0],indent=1)[:1500])
json.dump(out,open('n0.json','w'),indent=1)

# Cross-check with the second standard form (Bugeaud-Mignotte-Siksek / Lemma 7.2 of arXiv:0801.4459):
# Lam = (-k) * g^n - 1 (t = 2 factors), log|Lam| > -3*30^(t+4)*(t+1)^5.5*D^2(1+log D)(1+log tB) A1 A2.
worst2=0
for r in out:
    R=math.sqrt(r['R2']); A=math.sqrt(r['A2'])
    for tag in ('plus','minus'):
        x=r[tag]
        A1=max(2*x['h_g'],math.pi,0.16); A2=max(2*x['h_k'],math.pi,0.16)   # |log| <= pi on the unit circle
        C2=3*30**6*3**5.5*4*(1+math.log(2))*A1*A2
        # |1+k g^n| = |(-k) g^n - 1| <= sqrt(n/(A R^n))
        f=lambda n: -C2*(1+math.log(2*n)) - 0.5*(math.log(n)-math.log(A)-n*math.log(R))
        lo,hi=1.0,1e40
        for _ in range(300):
            mid=math.sqrt(lo*hi)
            if f(mid)>0: hi=mid
            else: lo=mid
        x['N0_bms']=hi; worst2=max(worst2,hi)
    r['N0']=max(r['N0'],r['plus']['N0_bms'],r['minus']['N0_bms'])
print('N0 (Matveev Thm 2.1, three logs):', max(max(r['plus']['N0'],r['minus']['N0']) for r in out))
print('N0 (second form, two factors):', worst2)
json.dump(out,open('n0.json','w'),indent=1)
