#!/usr/bin/env python3
"""M6, differential test with INVALID inputs: for a valid input.json and a battery of one-field perturbations, does the deployed circuit
(witness generator + `snarkjs wtns check` on the deployed .r1cs) accept exactly the inputs that the copy accepts (hinted solver + every row of the
copy's .r1cs holds)? A disagreement is printed. Valid-input agreement is the pilot's 48/100-input check; this is the other half.
"Accept" for the deployed circuit = its witness generator produced a witness and the check passed; "reject" = generator refusal (assertion) or failed check.
For the copy, "accept" = the solver found a full witness and all rows hold; "reject" = it did not. The solver failing is evidence of rejection only
because the copy's wires are functions of its inputs (forward propagation), which the Deposit determinism certificate shows for Deposit and which is
not shown here for Transact: a case where the copy "rejects" because the solver could not solve counts as such and is listed as 'unsolved'.
usage: match-differential.py <circuit> <valid input.json> <copy r1cs> <outdir>"""
import json, os, re, subprocess, sys, copy
c, base, r1cs, out = sys.argv[1:5]
HERE = os.path.abspath(os.path.dirname(os.path.abspath(__file__)) + '/..')
SJ = HERE + '/match/work/deps/node_modules/.bin/snarkjs'
B = (os.environ.get('UPSTREAM') or HERE + '/upstream') + '/privacy-pools-v2-monorepo/packages/circuits/build/' + c
P = 21888242871839275222246405745257275088548364400416034343698204186575808495617
os.makedirs(out, exist_ok=True)
d0 = json.load(open(base))
cases = []  # (name, mutator)
def add(name, f): cases.append((name, f))
def setv(path, fn):
    def f(d):
        t = d
        for k in path[:-1]: t = t[k]
        t[path[-1]] = str(fn(int(t[path[-1]]))) if not callable(getattr(fn, '__call__', None)) or True else None
    return f
def mk(path, fn):
    def f(d):
        t = d
        for k in path[:-1]: t = t[k]
        t[path[-1]] = str(fn(int(t[path[-1]])) % P)
    return f
n = len(d0['value']); m = len(d0['outputValue'])
dep = {k: int(d0[k]) for k in ('keystoreTreeDepth',)}
for k in ('stateRoot', 'keystoreRoot', 'associationSetRoot', 'amountOut', 'tokenIdOut', 'context', 'ownerAddress', 'privateNullifyingKey', 'privateRevocableKey', 'keystoreLeafIndex', 'tokenId'):
    add(k + ' +1', mk([k], lambda v: v + 1))
add('amountOut = 2^128', mk(['amountOut'], lambda v: 2**128)); add('tokenIdOut = 2^160', mk(['tokenIdOut'], lambda v: 2**160)); add('tokenId = 2^160', mk(['tokenId'], lambda v: 2**160))
add('tokenIdOut = 0', mk(['tokenIdOut'], lambda v: 0)); add('tokenIdOut = tokenId + 1', lambda d: d.__setitem__('tokenIdOut', str(int(d['tokenId']) + 1)))
for k in ('keystoreTreeDepth',):
    for name, v in (('+1', None), ('= 19', 19), ('= 63', 63), ('= 64', 64), ('= 0', 0), ('= p-1', P - 1), ('= 2^250', 2**250)):
        add(k + ' ' + name, (mk([k], lambda x: x + 1) if v is None else mk([k], lambda x, v=v: v)))
add('keystoreLeafIndex = 2^depth', lambda d: d.__setitem__('keystoreLeafIndex', str(2 ** int(d['keystoreTreeDepth']))))
add('keystoreSiblings[0] +1', mk(['keystoreSiblings', 0], lambda v: v + 1)); add('keystoreSiblings[17] +1 (above the depth unless depth=18)', mk(['keystoreSiblings', 17], lambda v: v + 1))
for i in range(n):
    for k in ('noteSecret', 'value', 'label', 'stateLeafIndex', 'stateTreeDepth', 'associationSetLeafIndex', 'associationSetTreeDepth', 'timestamp'):
        add('%s[%d] +1' % (k, i), mk([k, i], lambda v: v + 1))
    add('value[%d] = 2^128' % i, mk(['value', i], lambda v: 2**128)); add('value[%d] = p-1' % i, mk(['value', i], lambda v: P - 1))
    for k in ('stateTreeDepth', 'associationSetTreeDepth'):
        for name, v in (('= 0', 0), ('= 19', 19), ('= 23', 23), ('= 64', 64), ('= 2^250', 2**250)):
            add('%s[%d] %s' % (k, i, name), mk([k, i], lambda x, v=v: v))
    add('stateSiblings[%d][0] +1' % i, mk(['stateSiblings', i, 0], lambda v: v + 1)); add('stateSiblings[%d][21] +1 (above the depth unless depth=22)' % i, mk(['stateSiblings', i, 21], lambda v: v + 1))
    add('associationSetSiblings[%d][0] +1' % i, mk(['associationSetSiblings', i, 0], lambda v: v + 1)); add('associationSetSiblings[%d][17] +1' % i, mk(['associationSetSiblings', i, 17], lambda v: v + 1))
for j in range(m):
    add('outputNoteAddressHash[%d] +1' % j, mk(['outputNoteAddressHash', j], lambda v: v + 1))
    add('outputValue[%d] +1' % j, mk(['outputValue', j], lambda v: v + 1)); add('outputValue[%d] = 2^128' % j, mk(['outputValue', j], lambda v: 2**128))
    add('outputLabel[%d] +1' % j, mk(['outputLabel', j], lambda v: v + 1))
    if n > 1: add('outputLabel[%d] = label[0]' % j, lambda d, j=j: d['outputLabel'].__setitem__(j, d['label'][0]))
def run(*a):
    r = subprocess.run(a, capture_output=True, text=True); return r.returncode, re.sub(r'\x1b\[[0-9;]*m', '', r.stdout + r.stderr)
def dep_accept(fn, tag):
    rc, _ = run(SJ, 'wtns', 'calculate', B + '/%s_js/%s.wasm' % (c, c), fn, out + '/dep-%s.wtns' % tag)
    if rc: return False
    return 'FINISHED SUCCESSFULLY' in run(SJ, 'wtns', 'check', B + '/%s.r1cs' % c, out + '/dep-%s.wtns' % tag)[1]
def copy_accept(fn, tag):
    run('python3', '-I', HERE + '/tools/match-flatten-inputs.py', c, fn, out + '/flat-%s.json' % tag)
    rc, msg = run('python3', '-I', HERE + '/tools/match-solve.py', r1cs, out + '/flat-%s.json' % tag, out + '/copy-%s.wtns' % tag)
    return rc == 0, ('unsolved' if 'every row holds' not in msg else 'rows violated' if 'every row holds: NO' in msg else '')
agree = dis = 0; lines = []
for idx, (name, f) in enumerate(cases):
    d = copy.deepcopy(d0); f(d); tag = 'c%d' % idx; fn = out + '/in-%s.json' % tag; json.dump(d, open(fn, 'w'))
    a = dep_accept(fn, tag)
    try: b, why = copy_accept(fn, tag)
    except Exception as e: b, why = False, 'tool error ' + str(e)[:40]
    ok = a == b; agree += ok; dis += not ok
    lines.append('%-62s deployed %-6s copy %-6s %s %s' % (name, 'ACCEPT' if a else 'reject', 'ACCEPT' if b else 'reject', 'agree' if ok else 'DISAGREE', ('(' + why + ')') if (not b and why) else ''))
    print(lines[-1], flush=True)
print('\n%d cases, %d agree, %d DISAGREE; deployed accepts %d, rejects %d' % (len(cases), agree, dis, sum('deployed ACCEPT' in l for l in lines), sum('deployed reject' in l for l in lines)))
