import json, sys
sys.path.insert(0,'/home/claude/lrs-sieve/benchmark'); from dataset_doam4851 import load
from reduce import analyse
ds={d['id']:d for d in load()}
ids=[r['id'] for r in json.load(open('n0.json'))]
res=[]
for i in ids:
    (c,z),(d,w)=ds[i]['terms']
    r=analyse(c,z,d,w,('lin',))
    res.append(dict(id=i,c=c,z=z,d=d,w=w,N0=r['N0'],N1=r['N1'],plus=r['plus']['method'],minus=r['minus']['method']))
json.dump(res,open('red6.json','w'),indent=1)
print('N0 max',max(r['N0'] for r in res),'N1 max',max(r['N1'] for r in res),'N1 min',min(r['N1'] for r in res))
