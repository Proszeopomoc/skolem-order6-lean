import sys, json, time
sys.path.insert(0,'../../python'); sys.path.insert(0,'../../benchmark')
from crt_sieve import certify
from dataset_doam4851 import load
ids=[int(x) for x in sys.argv[1:]]
ds={d['id']:d for d in load()}
for i in ids:
    d=ds[i]; t=time.time()
    src,info=certify(d['coeffs'], d['init'], 10**30, f'Beat{i}')
    open(f'./certs/Beat{i}.lean','w').write(src)
    print(i, d['coeffs'], d['init'], 'gen %.1fs'%(time.time()-t), info, flush=True)
