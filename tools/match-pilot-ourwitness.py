#!/usr/bin/env python3
"""Pilot check: build file 2's witness vector from file 1's witness, using only the matching and the
linear rows that match-r1cs-semantic.py verified; then compare it with file 2's own witness and write it
as a .wtns for `snarkjs groth16 prove` with file 2's proving key.
usage: match-pilot-ourwitness.py A.r1cs B.r1cs OUT.wtns --wit-a a0.wtns [a1 ..] --wit-b b0.wtns [b1 ..]
(the matching uses all witness pairs; the vector is built from a0 and compared with b0, whose header is reused)
"""
import importlib.util, os, struct, sys
here = os.path.dirname(os.path.abspath(__file__))
sp = importlib.util.spec_from_file_location('sem', os.path.join(here, 'match-r1cs-semantic.py'))
sem = importlib.util.module_from_spec(sp); sp.loader.exec_module(sem)
cmp, P = sem.cmp, sem.P
ra, rb = cmp.read_r1cs(sys.argv[1]), cmp.read_r1cs(sys.argv[2])
args = sys.argv[4:]
i = args.index('--wit-b')
WA = [sem.read_wtns(x) for x in args[1:i]]
WB = [sem.read_wtns(x) for x in args[i + 1:]]
wa, wb = WA[0], WB[0]
ctx = {}
res = sem.analyse(ra, rb, WA, WB, verbose=False, ctx=ctx)
assert res == 'equivalent', res
xa, xb, pi, hb = ctx['xa'], ctx['xb'], ctx['pi'], ctx['hb']
lam = ctx['lam']
inv = {v: k for k, v in pi.items()}
nfix = rb.nFixed
vec = [None] * rb.nWires
vec[0] = 1
for w in range(1, nfix):
    vec[w] = wa[w]
red = {}  # reduced id of file 2 -> value
for nb in range(nfix, xb.nWires):
    if nb in inv:
        red[nb] = wa[xa.src[inv[nb]]] * pow(lam.get(inv[nb], 1), -1, P) % P
# helpers: row  h + sum(c*common) + k = 0
def val(col):
    kind, w = col
    return 1 if kind == 'z' else (vec[w] if w < nfix else red[w])
for (kind, h), row in hb.items():
    if kind != 'h':
        continue
    red[h] = (-sum(v * val(k) for k, v in row.items() if k != (kind, h))) % P
for w in range(nfix, rb.nWires):
    t, x = xb.alias[w]
    vec[w] = x if t == 'c' else (vec[x] if t == 'i' else (red[x] if t == 'r' else 0))
bad = sem.satisfies(rb, vec)
print('vector built from file 1\'s witness satisfies file 2\'s constraints:', 'yes' if bad is None else 'NO (row %d)' % bad)
for w in range(nfix, rb.nWires):
    if vec[w] != wb[w]:
        t, x = xb.alias[w]
        print('DEBUG wire %d differs: alias %s, in common matching %s, helper %s, proj %s own %s' % (w, (t, x if t == 'c' else x), x in inv if t == 'r' else None, ('h', x) in hb if t == 'r' else None, vec[w], wb[w]))
same = sum(1 for x, y in zip(vec, wb) if x == y)
print('entries equal to file 2\'s own witness for the same inputs: %d of %d' % (same, len(wb)))
d = bytearray(open(args[i + 1], 'rb').read())
n = struct.unpack('<I', d[8:12])[0]; p = 12; secs = {}
for _ in range(n):
    t, l = struct.unpack('<IQ', d[p:p+12]); secs[t] = (p + 12, l); p += 12 + l
o, _ = secs[2]; n8 = 32
for i, v in enumerate(vec):
    d[o + i * n8:o + (i + 1) * n8] = v.to_bytes(n8, 'little')
open(sys.argv[3], 'wb').write(d)
print('wrote', sys.argv[3])
