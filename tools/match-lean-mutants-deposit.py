#!/usr/bin/env python3
"""Lean-copy mutants of Deposit: for each exported mutant (match/Mutants/Deposit.lean), find an assignment that
the mutant's .r1cs ACCEPTS and that the deployed circuit forbids, and show it end to end with a test key.

"Forbidden" with the default predicate is the deployed circuit's own behaviour: an assignment (tokenId, value, context, noteAddressHash, depositSecret, outputCommitment) is forbidden if
value >= 2^128, or tokenId >= 2^160, or outputCommitment differs from the output of the DEPLOYED witness generator (the
deployed circuit determines the output uniquely from the inputs: M4 pilot) for the same in-range inputs. The predicate against the
frozen statement is tools/match-predicate-statement-deposit.py.
The predicate is a parameter: `--predicate FILE.py` (default tools/match-predicate-deployed.py) must define
forbidden(inputs, output, deployed_output) -> list of reasons; swap it for a predicate derived from the statement.
usage: match-lean-mutants-deposit.py [--predicate FILE.py] <mutants dir (honest d1..)> <inputs dir (in*.json)> <deployed build dir> <ptau> <out dir> [names..]
A mutant's witness generator refusing an input is NOT a result; only accepted assignments count.
"""
import json, os, subprocess, sys, re
import importlib.util
args = sys.argv[1:]; pred_path = os.path.dirname(os.path.abspath(__file__)) + '/match-predicate-deployed.py'
if args and args[0] == '--predicate': pred_path = os.path.abspath(args[1]); args = args[2:]
_sp = importlib.util.spec_from_file_location('pred', pred_path); pred = importlib.util.module_from_spec(_sp); _sp.loader.exec_module(pred)
mut, ins, dep, ptau, out = [os.path.abspath(x) for x in args[:5]]
names = args[5:] or ['honest'] + ['d%d' % i for i in range(1, 13)]
HERE = os.path.dirname(os.path.abspath(__file__)) + '/..'
SJ = os.path.abspath(HERE + '/match/work/deps/node_modules/.bin/snarkjs')
P = 21888242871839275222246405745257275088548364400416034343698204186575808495617
os.makedirs(out, exist_ok=True)
strip = lambda s: re.sub(r'\x1b\[[0-9;]*m', '', s)
def sj(*a):
    r = subprocess.run([SJ, *a], capture_output=True, text=True); return r.returncode, strip(r.stdout + r.stderr)
def read_wtns(p):
    import struct
    d = open(p, 'rb').read(); n = struct.unpack('<I', d[8:12])[0]; q = 12; secs = {}
    for _ in range(n):
        t, l = struct.unpack('<IQ', d[q:q + 12]); secs[t] = (q + 12, l); q += 12 + l
    o, l = secs[2]; return [int.from_bytes(d[o + i * 32:o + (i + 1) * 32], 'little') for i in range(l // 32)]
def dget(i): return json.load(open('%s/%s.json' % (ins, i)))
# input set: honest ones plus ones that violate a range
cases = sorted(f[:-5] for f in os.listdir(ins) if f.endswith('.json'))
def deployed_out(name):
    i = dget(name); w = '%s/dep-%s.wtns' % (out, name)
    rc, msg = sj('wtns', 'calculate', dep + '/deposit_js/deposit.wasm', '%s/%s.json' % (ins, name), w)
    if rc != 0: return None
    return read_wtns(w)[1]
dep_out = {c: deployed_out(c) for c in cases}
print('predicate:', pred.NAME)
print('deployed circuit on the %d inputs: ' % len(cases) + ', '.join('%s:%s' % (c, 'REFUSES' if v is None else 'out ' + str(v)[:10] + '..') for c, v in dep_out.items()))
rows = []
for m in names:
    r1 = '%s/%s/deposit.r1cs' % (mut, m); wasm = '%s/%s/deposit.wasm' % (mut, m)
    _, info = sj('r1cs', 'info', r1)
    wc = ' '.join(x.split(': ')[-1] for x in info.splitlines() if 'Wires' in x or 'Constraints' in x)
    print('\n== %s: wires/constraints %s' % (m, wc))
    found = []; d2fail = []
    for c in cases:
        w = '%s/%s-%s.wtns' % (out, m, c)
        rc, msg = sj('wtns', 'calculate', wasm, '%s/%s.json' % (ins, c), w)
        if rc != 0: print('   %-10s mutant witness generator refused (not a result)' % c); continue
        acc = 'FINISHED SUCCESSFULLY' in sj('wtns', 'check', r1, w)[1]
        vec = read_wtns(w); o = vec[1];         viol = pred.forbidden({k: int(v) for k, v in dget(c).items()}, o, dep_out[c])
        print('   %-10s mutant file %s; output %s..; forbidden: %s' % (c, 'ACCEPTS' if acc else 'rejects', str(o)[:10], ', '.join(viol) or 'no'))
        if acc and viol: found.append((c, viol))
        if hasattr(pred, 'expected_output') and acc is not None and int(dget(c)['value']) < 2**128 and int(dget(c)['tokenId']) < 2**160:
            # D2-style completeness: the statement's assignment (inputs, expected commitment) must be accepted. The mutant's own witness
            # with the output entry replaced by the expected commitment is checked; the mutant's other wires are determined by the inputs
            # (forward propagation of the Poseidon rounds), so a failure here is a rejection of that assignment.
            e = pred.expected_output({k: int(v) for k, v in dget(c).items()})
            import shutil, struct
            w2 = w + '.d2'; d = bytearray(open(w, 'rb').read()); n = struct.unpack('<I', d[8:12])[0]; q = 12; secs = {}
            for _ in range(n):
                t, l = struct.unpack('<IQ', d[q:q + 12]); secs[t] = (q + 12, l); q += 12 + l
            o2 = secs[2][0]; d[o2 + 32:o2 + 64] = e.to_bytes(32, 'little'); open(w2, 'wb').write(d)
            ok2 = 'FINISHED SUCCESSFULLY' in sj('wtns', 'check', r1, w2)[1]
            if not ok2: print('   %-10s D2: the mutant rejects the assignment with the statement\'s commitment (honest depositor refused)' % c); d2fail.append(c)
    rows.append((m, wc, found, d2fail))
    if m != 'honest' and found:
        # end to end with a test setup for the mutant's own r1cs, on the first accepted forbidden assignment
        c, viol = found[0]; z0 = '%s/%s-0.zkey' % (out, m); z = '%s/%s.zkey' % (out, m); vk = '%s/%s.vkey.json' % (out, m)
        sj('groth16', 'setup', r1, ptau, z0); sj('zkey', 'contribute', z0, z, '--name=match', '-e=mutant %s' % m); sj('zkey', 'export', 'verificationkey', z, vk)
        sj('groth16', 'prove', z, '%s/%s-%s.wtns' % (out, m, c), '%s/%s.proof.json' % (out, m), '%s/%s.public.json' % (out, m))
        print('   end to end (test key) for input %s: proof verifies: %s' % (c, 'OK' if 'OK!' in sj('groth16', 'verify', vk, '%s/%s.public.json' % (out, m), '%s/%s.proof.json' % (out, m))[1] else 'NO'))
print('\nSUMMARY (mutant, wires/constraints, inputs on which the mutant accepts an assignment the deployed circuit forbids):')
for m, wc, f, d2 in rows: print('  %-7s %-12s D1 violated on: %s%s' % (m, wc, '; '.join('%s [%s]' % (c, ','.join(v)) for c, v in f) or 'NONE', ('   | D2 refuted on: ' + ','.join(d2)) if d2 else ''))
nf = [m for m, wc, f, d2 in rows if m != 'honest' and not f and not d2]
print('\nMUTANTS WITH NO ACCEPTED FORBIDDEN INPUT: ' + (', '.join(nf) or 'none'))
