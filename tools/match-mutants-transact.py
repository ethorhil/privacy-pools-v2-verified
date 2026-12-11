#!/usr/bin/env python3
"""Concrete runs for the Transact mutants (match/Mutants/Transact.lean) at one size NxM: for each (mutant, scenario input) the hinted
solver (match-solve.py) looks for a witness of the MUTANT's .r1cs; accepted = a full witness exists that `snarkjs wtns check` passes (a refusal
is not a result). The accepted assignment (public signals: the witness's outputs and the input's public inputs, private inputs as read by PP.Main.Transact)
is judged against the statement @ tag statement-v1 (961cd6e), clauses T1-T8, with the independent oracle match-statement-oracle-transact.mjs for the
hash clauses (T1-T4, T8) and integer arithmetic for T5-T7 (all notes and created notes carry the one tokenId, as PP.Main.Transact reads them).
usage: match-mutants-transact.py <NxM> <mutants dir (honest leaftag depth6 range128 inherit perlabel tokencons /transact_NxM.r1cs)> <scenarios dir (*.json)> <out dir> [mutants..]"""
import json, os, subprocess, sys, re, struct
size, mdir, sdir, out = sys.argv[1], *[os.path.abspath(x) for x in sys.argv[2:5]]
names = sys.argv[5:] or ['honest', 'leaftag', 'depth6', 'range128', 'inherit', 'perlabel', 'tokencons']
HERE = os.path.dirname(os.path.abspath(__file__)); ROOT = os.path.abspath(HERE + '/..')
SJ = ROOT + '/match/work/deps/node_modules/.bin/snarkjs'
n, m = map(int, size.split('x'))
os.makedirs(out, exist_ok=True)
strip = lambda s: re.sub(r'\x1b\[[0-9;]*m', '', s)
def read_wtns(p):
    d = open(p, 'rb').read(); k = struct.unpack('<I', d[8:12])[0]; q = 12; secs = {}
    for _ in range(k):
        t, l = struct.unpack('<IQ', d[q:q + 12]); secs[t] = (q + 12, l); q += 12 + l
    o, l = secs[2]; return [int.from_bytes(d[o + i * 32:o + (i + 1) * 32], 'little') for i in range(l // 32)]
cases = sorted(f[:-5] for f in os.listdir(sdir) if f.endswith('.json'))
ins = {c: json.load(open('%s/%s.json' % (sdir, c))) for c in cases}
env = dict(os.environ, DEPS_DIR=os.environ.get('DEPS_DIR', ROOT + '/match/work/deps'))
orc = json.loads(subprocess.run(['node', HERE + '/match-statement-oracle-transact.mjs', 'oracle'], input=json.dumps([ins[c] for c in cases]), capture_output=True, text=True, env=env, check=True).stdout)
orc = dict(zip(cases, orc))
def judge(x, o, wt):
    nh, oc = wt[1:1 + n], wt[1 + n:1 + n + m]; why = []
    I = lambda k: int(x[k]); tok = I('tokenId')
    if I('keystoreRoot') != int(o['t1']): why.append('T1 keystore climb')
    for i in range(n):
        if I('stateRoot') != int(o['t2'][i]): why.append('T2 note %d not in state (stateRoot %s.. != climb %s..)' % (i, x['stateRoot'][:8], o['t2'][i][:8])); break
    for i in range(n):
        if I('associationSetRoot') != int(o['t3'][i]): why.append('T3 label %d' % i); break
    for i in range(n):
        if nh[i] != int(o['t4'][i]): why.append('T4 nullifier %d' % i); break
    for j in range(m):
        if oc[j] != int(o['t8'][j]): why.append('T8 output commitment %d' % j); break
    vin = sum(int(v) for v in x['value']); vout = sum(int(v) for v in x['outputValue']); amt = I('amountOut'); tout = I('tokenIdOut')
    if (vin != vout + (amt if tout == tok else 0)) or (tout != tok and amt != 0):
        why.append('T5 conservation (spent %d, created %d, paid out %d in token %s..)' % (vin, vout, amt, str(tout)[:6]))
    for l in set(x['outputLabel']):
        if sum(int(v) for v, ll in zip(x['outputValue'], x['outputLabel']) if ll == l) > sum(int(v) for v, ll in zip(x['value'], x['label']) if ll == l):
            why.append('T6 label %s.. receives more than was spent under it' % l[:8]); break
    for j in range(m):
        if x['outputLabel'][j] not in x['label']: why.append('T7 output %d label %s.. is no spent note label' % (j, x['outputLabel'][j][:8])); break
    return why
print('predicate: statement @ tag statement-v1 = 961cd6e: T1-T8 (oracle: match-statement-oracle-transact.mjs; T5-T7 integer arithmetic)')
found = {}
for mu in names:
    r1cs = '%s/%s/transact_%s.r1cs' % (mdir, mu, size)
    print('\n== %s (%s)' % (mu, size))
    for c in cases:
        flat = '%s/%s-flat.json' % (out, c); w = '%s/%s-on-%s.wtns' % (out, c, mu)
        subprocess.run(['python3', '-I', HERE + '/match-flatten-inputs.py', 'transact_' + size, '%s/%s.json' % (sdir, c), flat], check=True, capture_output=True)
        if os.path.exists(w): os.remove(w)
        r = subprocess.run(['python3', '-I', HERE + '/match-solve.py', r1cs, flat, w], capture_output=True, text=True)
        solved = os.path.exists(w) and 'every row holds: yes' in r.stdout
        if os.path.exists(w) and not solved: os.remove(w)
        if not solved:
            print('   %-10s mutant file rejects (no witness)' % c); continue
        rc = subprocess.run([SJ, 'wtns', 'check', r1cs, w], capture_output=True, text=True)
        ok = 'FINISHED SUCCESSFULLY' in strip(rc.stdout + rc.stderr)
        why = judge(ins[c], orc[c], read_wtns(w))
        print('   %-10s mutant file ACCEPTS (wtns check %s); forbidden by the statement: %s' % (c, 'PASS' if ok else 'FAIL', '; '.join(why) or 'no'))
        if why and mu != 'honest': found.setdefault(mu, []).append(c)
print('\naccepted-and-forbidden per mutant: %s' % found)
json.dump(found, open(out + '/accepted-forbidden.json', 'w'))
