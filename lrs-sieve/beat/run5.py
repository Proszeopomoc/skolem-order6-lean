"""Order-5 equal-amplitude family: u(n) = a rho^n + 2Re(c z^n) + 2Re(d w^n)."""
import json, sys, time
sys.path.insert(0,'/home/claude/lrs-sieve/benchmark'); from dataset_doam4851 import PAIRS, COEFS
from reduce import analyse, gm, nrm
def polymul(A,B):
    R=[0]*(len(A)+len(B)-1)
    for i,x in enumerate(A):
        for j,y in enumerate(B): R[i+j]+=x*y
    return R
def instance(a,rho,c,z,d,w):
    P=[-rho,1]
    for q in (z,w): P=polymul(P,[nrm(q),-2*q[0],1])
    r=len(P)-1; coeffs=[-P[r-1-i] for i in range(r)]
    def val(n):
        zp=(1,0); wp=(1,0)
        for _ in range(n): zp=gm(zp,z); wp=gm(wp,w)
        return a*rho**n+2*gm(c,zp)[0]+2*gm(d,wp)[0]
    return coeffs,[val(n) for n in range(r)],val
part=int(sys.argv[1]); nparts=int(sys.argv[2])
EQ=[(c,d) for c in COEFS for d in COEFS if nrm(c)==nrm(d)]
jobs=[(pi,rho,a,c,d) for pi in range(len(PAIRS)) for rho in (1,2,3) for a in (1,-1,2,-3) for c,d in EQ]
out=[]; t0=time.time()
for j,(pi,rho,a,c,d) in enumerate(jobs):
    if j%nparts!=part: continue
    z,w=PAIRS[pi]
    r=analyse(c,z,d,w,('exp',a,rho))
    coeffs,init,val=instance(a,rho,c,z,d,w)
    zeros=[n for n in range(r['N1']) if val(n)==0]
    out.append(dict(job=j,pair=pi,rho=rho,a=a,c=c,z=z,d=d,w=w,coeffs=coeffs,init=init,N0=r['N0'],N1=r['N1'],zeros=zeros,
                    plus=r['plus']['method'],minus=r['minus']['method']))
json.dump(out,open(f'red5_{part}.json','w'))
print(part,len(out),'%.0fs'%(time.time()-t0))
