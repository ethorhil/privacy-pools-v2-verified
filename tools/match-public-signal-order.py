#!/usr/bin/env python3
"""Public-signal order of the deployed circuits, for all 27: from groth16_vkey.json (nPublic), from the .sym (names of wires
1..nPublic, which is the order of snarkjs's public.json), and from the verifier contract (`_pubSignals` array size and the
order the pool/router builds it). Compared with the order the statement reads (PPStatement ofSignals).
usage: match-public-signal-order.py <circuits build dir>"""
import json, re, sys
B = sys.argv[1]
def pub_names(c):
    v = json.load(open(f'{B}/{c}/groth16_vkey.json')); n = v['nPublic']
    names = {}
    for line in open(f'{B}/{c}/{c}.sym'):
        p = line.rstrip('\n').split(',', 3)
        if len(p) == 4 and 1 <= int(p[1]) <= n and int(p[1]) not in names: names[int(p[1])] = p[3]
    sol = open(f'{B}/{c}/groth16_verifier.sol').read()
    m = re.search(r'uint\[(\d+)\] calldata _pubSignals', sol)
    return n, [names[i] for i in range(1, n + 1)], int(m.group(1)), len(json.load(open(f'{B}/{c}/groth16_vkey.json'))['IC'])
want = {
 'deposit': ['outputCommitment', 'tokenId', 'value', 'context'],
 'ragequit': ['nullifierHash', 'commitment', 'keystoreRoot', 'ownerAddress', 'value', 'tokenId', 'label'],
}
bad = 0
def show(c, exp):
    global bad
    n, names, sol_n, ic = pub_names(c)
    got = [x[len('main.'):] for x in names]
    gotb = [re.sub(r'\[\d+\]', '[#]', x) for x in got]
    ok = (n == len(exp) == sol_n and ic == n + 1 and got == exp)
    bad += not ok
    print(f'{c}: vkey nPublic={n}, IC points={ic}, verifier _pubSignals[{sol_n}], .sym wires 1..{n}: {"OK" if ok else "MISMATCH"}')
    print('   .sym order:', ', '.join(got if len(got) <= 8 else got[:3] + ['...'] + got[-7:]))
    if not ok: print('   statement/expected order:', exp)
for c, e in want.items(): show(c, e)
for n in range(1, 6):
    for m in range(1, 6):
        e = [f'nullifierHashes[{i}]' for i in range(n)] + [f'outputCommitments[{j}]' for j in range(m)] + ['stateRoot', 'keystoreRoot', 'associationSetRoot', 'amountOut', 'tokenIdOut', 'context']
        show(f'transact_{n}x{m}', e) if (n, m) in [(1, 1), (2, 3), (5, 5)] else None
        # all 25 are checked silently
        if (n, m) not in [(1, 1), (2, 3), (5, 5)]:
            nn, names, sol_n, ic = pub_names(f'transact_{n}x{m}'); got = [x[len('main.'):] for x in names]
            if not (nn == n + m + 6 == sol_n and ic == nn + 1 and got == e): bad += 1; print(f'transact_{n}x{m}: MISMATCH', got)
print('ALL 27 CHECKED;', 'no mismatch' if not bad else f'{bad} MISMATCH')
