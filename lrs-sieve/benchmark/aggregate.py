"""Combine shard results into summary.json and SUMMARY.md."""
import json, glob, sys, os, collections
d = sys.argv[1] if len(sys.argv) > 1 else 'out'
recs = []
for f in sorted(glob.glob(os.path.join(d, '**', 'results_*.jsonl'), recursive=True)):
    recs += [json.loads(l) for l in open(f)]
recs.sort(key=lambda r: r['id'])
ids = [r['id'] for r in recs]
lean_run = any('lean_ok' in r for r in recs)
tab = collections.Counter()
for r in recs:
    if 'error' in r:
        out = 'sieve failed'
    else:
        out = 'no zero < 2^B' if not r['zeros'] else 'zeros: ' + ','.join(map(str, r['zeros']))
        out = 'no zero < 2^B' if not r['zeros'] else 'has zero(s) < 2^B'
    if lean_run and 'error' not in r:
        out += ' [Lean ' + ('PASS' if r.get('lean_ok') else 'FAIL') + ']'
    tab[(r['doam'], out)] += 1
summary = dict(sequences=len(recs), distinct_ids=len(set(ids)), lean_checked=lean_run,
               table={f'{k[0]} | {k[1]}': v for k, v in sorted(tab.items())},
               zero_sequences={r['id']: r['zeros'] for r in recs if r.get('zeros')},
               failures=[r['id'] for r in recs if 'error' in r or (lean_run and not r.get('lean_ok'))],
               max_lean_seconds=max((r.get('lean_seconds', 0) for r in recs), default=0),
               total_lean_seconds=round(sum(r.get('lean_seconds', 0) for r in recs)))
json.dump(summary, open(os.path.join(d, 'summary.json'), 'w'), indent=1)
lines = ['# lrs-sieve on the DOAM 4851 benchmark', '',
         f"Sequences: {len(recs)} (distinct ids {len(set(ids))}); Lean checked: {lean_run}", '',
         '| DOAM 1.1 status | lrs-sieve result | count |', '|---|---|---|']
lines += [f'| {k[0]} | {k[1]} | {v} |' for k, v in sorted(tab.items())]
lines += ['', f"Failures: {summary['failures'][:50]}", '',
          f"Lean: total {summary['total_lean_seconds']} s, max {summary['max_lean_seconds']} s per certificate"]
open(os.path.join(d, 'SUMMARY.md'), 'w').write('\n'.join(lines) + '\n')
print('\n'.join(lines))
