#!/usr/bin/env python3
"""Context test: change ONLY the `context` public signal of an honest proof; the verifier must
reject. For each circuit: witness from the given generator, proof with the given key, honest verification must give OK, then the same
proof is verified with public.json whose context entry alone is (a) +1, (b) another random field element, (c) 0 (if not already),
each must give "Invalid proof". Also the control: a proof made for the new context (new witness, same inputs otherwise) verifies,
so the rejection is about the binding of the proof to its context and not about a broken key.
usage: match-context-test.py <label> <wasm> <zkey> <vkey> <input.json> <context public index> <outdir> [<wasm is .wtns-mode: pass 'WTNS' as wasm and inputs.json is a .wtns>]
(the new-context control needs the generator: skipped in wtns mode)"""
import json, os, random, re, subprocess, sys
label, wasm, zkey, vkey, inp, idx, out = sys.argv[1:8]; idx = int(idx)
SJ = os.environ.get('SNARKJS') or os.path.abspath(os.path.dirname(os.path.abspath(__file__)) + '/../match/work/deps/node_modules/.bin/snarkjs')
P = 21888242871839275222246405745257275088548364400416034343698204186575808495617
os.makedirs(out, exist_ok=True)
def sj(*a):
    r = subprocess.run([SJ, *a], capture_output=True, text=True); return r.returncode, re.sub(r'\x1b\[[0-9;]*m', '', r.stdout + r.stderr)
def verify(pub, proof):
    rc, m = sj('groth16', 'verify', vkey, pub, proof); last = m.strip().splitlines()[-1]
    return ('OK' if 'OK!' in last else 'Invalid' if 'Invalid proof' in last else 'ERR:' + last)
w, pf, pb = out + '/w.wtns', out + '/proof.json', out + '/public.json'
if wasm == 'WTNS': w = inp
else:
    rc, m = sj('wtns', 'calculate', wasm, inp, w)
    if rc: print(label, 'WITNESS-FAILED', m[-120:]); sys.exit(2)
rc, m = sj('groth16', 'prove', zkey, w, pf, pb)
if rc: print(label, 'PROVE-FAILED', m[-120:]); sys.exit(2)
pub = json.load(open(pb)); honest = verify(pb, pf); res = {'honest': honest}
rnd = random.Random(sum(map(ord, label)))
variants = {'context+1': (int(pub[idx]) + 1) % P, 'context=random': rnd.randrange(P), 'context=0': 0 if int(pub[idx]) != 0 else 1}
for name, v in variants.items():
    q = list(pub); q[idx] = str(v); fn = out + '/public_' + name.replace('=', '_').replace('+', 'p') + '.json'; json.dump(q, open(fn, 'w')); res[name] = verify(fn, pf)
# control: a valid proof for the changed context exists (new witness, only context changed)
if wasm != 'WTNS':
    d = json.load(open(inp)); d['context'] = str(variants['context+1']); json.dump(d, open(out + '/in_ctx2.json', 'w'))
    rc, m = sj('wtns', 'calculate', wasm, out + '/in_ctx2.json', out + '/w2.wtns')
    if rc == 0 and sj('groth16', 'prove', zkey, out + '/w2.wtns', out + '/proof2.json', out + '/public2.json')[0] == 0:
        p2 = json.load(open(out + '/public2.json')); only = [i for i in range(len(p2)) if p2[i] != pub[i]]
        res['control: proof for context+1 verifies'] = verify(out + '/public2.json', out + '/proof2.json'); res['control: only the context signal differs'] = 'yes' if only == [idx] else 'NO %s' % only
        res['cross: old proof with new proof\'s signals'] = verify(out + '/public2.json', pf)
    else: res['control'] = 'could not make a proof for the changed context'
ok = res['honest'] == 'OK' and all(res[k] == 'Invalid' for k in variants) and res.get('control: proof for context+1 verifies', 'OK') == 'OK' and res.get("cross: old proof with new proof's signals", 'Invalid') == 'Invalid'
print('%s\t%s\t%s' % (label, 'PASS' if ok else 'FAIL', json.dumps(res)))
sys.exit(0 if ok else 1)
