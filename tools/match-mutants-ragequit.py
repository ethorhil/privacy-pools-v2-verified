#!/usr/bin/env python3
"""Concrete runs for the Ragequit mutants (match/Mutants/Ragequit.lean): for each (mutant, scenario input) the hinted solver
(match-solve.py) looks for a witness of the MUTANT's .r1cs; accepted = a full witness exists and `snarkjs wtns check` passes (a refusal
is not a result). The accepted assignment is judged against the statement @ tag statement-v1 (961cd6e) by the independent oracle
match-statement-oracle-ragequit.mjs:
  R1 Authorised: keystoreRoot (public) = climb(leaf, pathOf(...))      R2 NoteOpens: commitment (public) = noteCommitment(...)
  R3 Nullifier: nullifierHash (public) = h2(privateNullifyingKey, commitment (public))
forbidden = at least one of R1-R3 violated. Reference: the honest copy (flags all true) on the same input.
usage: match-mutants-ragequit.py <mutants dir (honest depth6 nullifier token160 /ragequit.r1cs)> <scenarios dir (*.json)> <out dir> [names..]"""
import json, os, subprocess, sys, re
mdir, sdir, out = [os.path.abspath(x) for x in sys.argv[1:4]]
names = sys.argv[4:] or ['honest', 'depth6', 'nullifier', 'token160']
HERE = os.path.dirname(os.path.abspath(__file__)); ROOT = os.path.abspath(HERE + '/..')
SJ = ROOT + '/match/work/deps/node_modules/.bin/snarkjs'
os.makedirs(out, exist_ok=True)
strip = lambda s: re.sub(r'\x1b\[[0-9;]*m', '', s)
def read_wtns(p):
    import struct
    d = open(p, 'rb').read(); n = struct.unpack('<I', d[8:12])[0]; q = 12; secs = {}
    for _ in range(n):
        t, l = struct.unpack('<IQ', d[q:q + 12]); secs[t] = (q + 12, l); q += 12 + l
    o, l = secs[2]; return [int.from_bytes(d[o + i * 32:o + (i + 1) * 32], 'little') for i in range(l // 32)]
cases = sorted(f[:-5] for f in os.listdir(sdir) if f.endswith('.json'))
ins = {c: json.load(open('%s/%s.json' % (sdir, c))) for c in cases}
env = dict(os.environ, DEPS_DIR=os.environ.get('DEPS_DIR', ROOT + '/match/work/deps'))
orc = json.loads(subprocess.run(['node', HERE + '/match-statement-oracle-ragequit.mjs'], input=json.dumps([ins[c] for c in cases]), capture_output=True, text=True, env=env, check=True).stdout)
orc = dict(zip(cases, orc))
print('predicate: statement @ tag statement-v1 = 961cd6e: R1_Authorised, R2_NoteOpens, R3_Nullifier (oracle: match-statement-oracle-ragequit.mjs)')
accepted_forbidden = {}
for m in names:
    r1cs = '%s/%s/ragequit.r1cs' % (mdir, m)
    print('\n== %s' % m)
    for c in cases:
        flat = '%s/%s-flat.json' % (out, c); w = '%s/%s-on-%s.wtns' % (out, c, m)
        subprocess.run(['python3', '-I', HERE + '/match-flatten-inputs.py', 'ragequit', '%s/%s.json' % (sdir, c), flat], check=True, capture_output=True)
        r = subprocess.run(['python3', '-I', HERE + '/match-solve.py', r1cs, flat, w], capture_output=True, text=True)
        solved = os.path.exists(w) and 'every row holds: yes' in r.stdout
        if os.path.exists(w) and not solved: os.remove(w)
        if not solved:
            print('   %-12s mutant file rejects (no witness: %s)' % (c, [l for l in r.stdout.splitlines() if 'every row' in l or 'no solution' in l.lower()][:1])); continue
        chk = strip(subprocess.run([SJ, 'wtns', 'check', r1cs, w], capture_output=True, text=True).stdout + '')
        ok = 'FINISHED SUCCESSFULLY' in chk or subprocess.run([SJ, 'wtns', 'check', r1cs, w], capture_output=True, text=True).returncode == 0
        wt = read_wtns(w); nh, cm = wt[1], wt[2]; x = ins[c]; o = orc[c]
        why = []
        if int(x['keystoreRoot']) != int(o['root']): why.append('R1: keystoreRoot %s.. != climb %s..' % (x['keystoreRoot'][:10], o['root'][:10]))
        if cm != int(o['commitment']): why.append('R2: commitment != noteCommitment')
        # R3 against the PUBLIC commitment: nullifier must be h2(nk, cm); the oracle's nullifier is h2(nk, statement commitment); equal when cm is the statement's
        if nh != int(o['nullifier']) and cm == int(o['commitment']): why.append('R3: nullifierHash != h2(nk, commitment)')
        print('   %-12s mutant file ACCEPTS (wtns check %s); nullifierHash %s.. commitment %s..; forbidden by the statement: %s' % (c, 'PASS' if ok else 'FAIL', str(nh)[:10], str(cm)[:10], '; '.join(why) or 'no'))
        if why and m != 'honest': accepted_forbidden.setdefault(m, c)
print('\nforbidden-and-accepted per mutant (first scenario): %s' % accepted_forbidden)
json.dump(accepted_forbidden, open(out + '/accepted-forbidden.json', 'w'))
