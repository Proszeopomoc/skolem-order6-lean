import random, sympy as sp
from padic import *
ds=load(); random.seed(7)
g3=[d for d in ds if d['doam']=='UNKNOWN' and not (comps(d['terms'][0][0]) & {-x for x in comps(d['terms'][1][0])})]
K=24
res={'beat':[0,0],'other':[0,0]}   # [classes, classes with zhat==0 (anchor)]
rows=[]
for d in random.sample(g3,30):
    t=d['terms']; (c,z),(dd,w)=t; N=z[0]**2+z[1]**2
    diff=abs((c[0]**2+c[1]**2)-(dd[0]**2+dd[1]**2))
    beatq=[q for q in sp.primefactors(diff) if q>2 and N%q and q<60]
    others=[q for q in (3,7,11,19,23,31) if q not in beatq and N%q and diff%q]
    for kind,qs in (('beat',beatq),('other',others[:max(1,len(beatq))])):
        for q in qs:
            P=period1(t,q)
            for r in range(P):
                s=zhat(t,q,r,P,K)
                n_q=(r+P*s)%q**K
                res[kind][0]+=1; res[kind][1]+= (n_q==0)
    rows.append((d['id'],diff,beatq))
print(rows[:8])
for k,(a,b) in res.items(): print(k,'classes',a,'anchors (zhat=0)',b,'%.3f'%(b/a if a else 0))
