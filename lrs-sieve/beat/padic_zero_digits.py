import sys, random
sys.path.insert(0,'/home/claude/lrs-sieve/benchmark')
from dataset_doam4851 import load
U4=[(1,0),(0,1),(-1,0),(0,-1)]
def gm(a,b,M=None):
    r=(a[0]*b[0]-a[1]*b[1], a[0]*b[1]+a[1]*b[0])
    return (r[0]%M,r[1]%M) if M else r
def gp(z,n,M):
    r=(1,0); a=(z[0]%M,z[1]%M)
    while n:
        if n&1: r=gm(r,a,M)
        a=gm(a,a,M); n>>=1
    return r
def comps(c): return {gm(c,e)[0] for e in U4}
def u_mod(terms,n,M):
    s=n
    for c,z in terms: s+=2*gm(c,gp(z,n,M),M)[0]
    return s%M
def period1(terms,q):
    # order of all roots mod q (in F_q or F_{q^2})
    D = q-1 if q%4==1 else q*q-1
    P=1
    from math import gcd
    for _,z in terms:
        o=next(d for d in sorted(x for x in range(1,D+1) if D%x==0) if gp(z,d,q)==(1,0))
        P=P*o//gcd(P,o)
    return P
def zhat(terms,q,r,P,K):
    # digits of s in Z_q with u(r+P*s) = 0 ; unique
    s=0
    for j in range(K):
        M=q**(j+1)
        for t in range(q):
            if u_mod(terms, r+P*(s+t*q**j), M)==0: s+=t*q**j; break
        else: return None
    return s
def digits(s,q,K): return [(s//q**i)%q for i in range(K)]
def periodic(ds):
    # eventually periodic with period <= len/3 ?
    n=len(ds)
    for start in range(0,n//2):
        for per in range(1,(n-start)//3+1):
            if all(ds[i]==ds[i+per] for i in range(start,n-per)): return (start,per)
    return None
if __name__=='__main__':
    ds=load(); random.seed(1)
    g3=[d for d in ds if d['doam']=='UNKNOWN' and not (comps(d['terms'][0][0]) & {-x for x in comps(d['terms'][1][0])})]
    K=36; found=0; tested=0
    for d in random.sample(g3,25):
        t=d['terms']; N=t[0][1][0]**2+t[0][1][1]**2
        for q in (3,7,11):
            if N%q==0: continue
            P=period1(t,q)
            for r in range(P):
                s=zhat(t,q,r,P,K); tested+=1
                pr=periodic(digits(s,q,K))
                if pr: found+=1; print('periodic?',d['id'],q,r,pr,digits(s,q,K))
    print('classes tested',tested,'periodic-looking',found)
