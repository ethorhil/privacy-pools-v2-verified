#!/usr/bin/env python3
"""M2, second half: check the ceremony transcript against the `snarkjs zkey verify` logs, as CEREMONY.md describes.
Per circuit: contributions 1..500 printed by zkey verify equal the transcript's serverContributionHash in
contributionIndex order; contribution 501 (beacon) equals finalContributionHash; the beacon generator equals the
transcript's beaconHash and the iterations exponent is 10; finalZkeyHash equals the sha256 of groth16_pkey.zkey;
the chain hash sha256(prev || serverContributionHash) from 32 zero bytes equals each receipt's chainHash and the
last equals finalChainHash. The verificationKey in the transcript equals build/<c>/groth16_vkey.json.
usage: match-m2-transcript-check.py transcript.json <dir of <c>.log> <circuits build dir>"""
import hashlib, json, re, sys
tr = json.load(open(sys.argv[1])); logs, build = sys.argv[2], sys.argv[3]
ansi = re.compile(r'\x1b\[[0-9;]*m')
beacon = tr['ceremony']['beaconHash'].lower()
rec = {}
for r in tr['receipts']:
    rec.setdefault(r['circuitId'], {})[int(r['contributionIndex'])] = r
bad = 0
for c in tr['circuits']:
    cid = c['circuitId']; txt = ansi.sub('', open(f'{logs}/{cid}.log').read())
    hs = {}
    for m in re.finditer(r'contribution #(\d+) ([^:\n]+):\n((?:\t\t[0-9a-f ]+\n){4})', txt):
        hs[int(m.group(1))] = ''.join(m.group(3).split())
    gen = re.search(r'Beacon generator: ([0-9a-f]+)', txt).group(1); it = re.search(r'Beacon iterations Exp: (\d+)', txt).group(1)
    R = rec[cid]; errs = []
    if sorted(R) != list(range(1, 501)): errs.append('receipt indices not 1..500')
    if sorted(hs) != list(range(1, 502)): errs.append('log has %d contributions' % len(hs))
    for k in range(1, 501):
        if hs.get(k) != R[k]['serverContributionHash'][2:].lower(): errs.append('contribution %d differs' % k); break
    if hs.get(501) != c['finalContributionHash'][2:].lower(): errs.append('beacon contribution != finalContributionHash')
    if '0x' + gen != beacon: errs.append('beacon generator != beaconHash')
    if it != '10': errs.append('beacon iterations %s' % it)
    z = hashlib.sha256(open(f'{build}/{cid}/groth16_pkey.zkey', 'rb').read()).hexdigest()
    if '0x' + z != c['finalZkeyHash'].lower(): errs.append('zkey sha256 != finalZkeyHash')
    prev = bytes(32)
    for k in range(1, 501):
        prev = hashlib.sha256(prev + bytes.fromhex(R[k]['serverContributionHash'][2:])).digest()
        if '0x' + prev.hex() != R[k]['chainHash'].lower(): errs.append('chain hash %d differs' % k); break
    if '0x' + prev.hex() != c['finalChainHash'].lower(): errs.append('final chain hash differs')
    vk = c['verificationKey']; vk = json.loads(vk) if isinstance(vk, str) else vk
    if vk != json.load(open(f'{build}/{cid}/groth16_vkey.json')): errs.append('transcript vkey != groth16_vkey.json')
    print(cid, 'OK' if not errs else 'FAIL ' + '; '.join(errs)); bad += bool(errs)
print(len(tr['circuits']), 'circuits,', bad, 'failing')
sys.exit(1 if bad else 0)
