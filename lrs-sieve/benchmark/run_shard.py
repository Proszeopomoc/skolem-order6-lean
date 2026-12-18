"""Run lrs-sieve on shard `k` of `K` of the DOAM 4851 benchmark.

python3 run_shard.py K k OUTDIR [--bits 64] [--lean]
Writes OUTDIR/results_k.jsonl (one line per sequence) and, with --lean,
OUTDIR/certs/Seq<id>.lean, checking each with `lean` (LEAN_PATH must point
at the built LrsSieve library).
"""
import sys, os, json, time, subprocess, argparse
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'python'))
from lrs_sieve import sieve, emit_lean
from dataset_doam4851 import load

ap = argparse.ArgumentParser()
ap.add_argument('K', type=int); ap.add_argument('k', type=int); ap.add_argument('out')
ap.add_argument('--bits', type=int, default=64)
ap.add_argument('--lean', action='store_true')
ap.add_argument('--jobs', type=int, default=1)
a = ap.parse_args()
os.makedirs(os.path.join(a.out, 'certs'), exist_ok=True)
items = [x for x in load() if x['id'] % a.K == a.k]
results, pending = [], []

def finish(rec, proc, t0, path):
    out, _ = proc.communicate()
    rec['lean_seconds'] = round(time.time() - t0, 1)
    rec['lean_ok'] = proc.returncode == 0 and 'depends on axioms: [propext, Classical.choice, Quot.sound]' in out
    if not rec['lean_ok']:
        rec['lean_log'] = out[-2000:]

for x in items:
    rec = dict(id=x['id'], doam=x['doam'], coeffs=x['coeffs'], init=x['init'])
    t = time.time()
    try:
        r = sieve(x['coeffs'], x['init'], a.bits)
        rec.update(p=r['p'], L0=r['L0'], levels=len(r['levels']), zeros=r['zeros'],
                   zero_kind={str(k): v for k, v in r['zero_kind'].items()}, dead=r['dead'])
        ok = True
    except Exception as e:
        rec.update(error=str(e)[:200]); ok = False
    rec['sieve_seconds'] = round(time.time() - t, 2)
    if ok and a.lean:
        name = f"Seq{x['id']}"
        path = os.path.join(a.out, 'certs', name + '.lean')
        open(path, 'w').write(emit_lean(name, x['coeffs'], x['init'], r))
        while len(pending) >= a.jobs:
            prec, proc, t0, pth = pending.pop(0)
            finish(prec, proc, t0, pth)
        proc = subprocess.Popen(['lean', path], stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
        pending.append((rec, proc, time.time(), path))
    results.append(rec)
    print(rec['id'], rec.get('zeros', rec.get('error')), rec['sieve_seconds'], flush=True)
for prec, proc, t0, pth in pending:
    finish(prec, proc, t0, pth)
with open(os.path.join(a.out, f'results_{a.k}.jsonl'), 'w') as f:
    for rec in results:
        f.write(json.dumps(rec) + '\n')
