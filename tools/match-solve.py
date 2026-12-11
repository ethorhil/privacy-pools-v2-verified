#!/usr/bin/env python3
"""A forward solver with hints: from the values of the input wires, find a full witness of an .r1cs.

Not a witness generator of the circuit: it only looks at the constraints. It
  1. propagates: a row with one unknown wire that enters linearly with non-zero coefficient fixes it;
  2. when stuck, applies two hints:
     (bits)  a row whose unknown wires have coefficients s*2^e (distinct e) and whose rest is known:
             the target is written in binary (must be < 2^(top+1), else no solution);
     (free)  a row in which only one unknown wire has a non-zero linear coefficient (the others multiply a
             known zero, as the inverse in IsZero when the input is 0): that one is fixed, the rest stay open;
  3. when still stuck, a wire that no row can fix is set to 0 and propagation resumes (counted and printed).
The result is accepted only if every row holds (checked here, and again by `snarkjs wtns check`).
usage: match-solve.py file.r1cs inputs.json(key 'in': values of wires nOut+1..nFixed-1) OUT.wtns [reference.wtns]
With a reference witness of another system for the same inputs, the output wires are compared.
"""
import importlib.util
import json
import os
import struct
import sys
from collections import deque

here = os.path.dirname(os.path.abspath(__file__))
sp = importlib.util.spec_from_file_location('mut', os.path.join(here, 'match-mutants.py'))
mut = importlib.util.module_from_spec(sp)
sp.loader.exec_module(mut)
cmp, sem, P = mut.cmp, mut.sem, mut.P
POW2 = {pow(2, e, P): e for e in range(0, 300)}


class Solver:
    def __init__(self, r, inputs):
        self.r = r
        self.S = mut.System(r)
        self.rows = self.S.rows
        self.by_wire = self.S.by_wire
        self.val = [None] * r.nWires
        self.val[0] = 1
        self.stats = {'propagated': 0, 'bits': 0, 'free-row': 0, 'default-zero': 0}
        self.unk = {}
        self.done = set()
        self.q = deque()
        for i, row in enumerate(self.rows):
            ws = {w for lc in row for w in lc if w}
            self.unk[i] = len(ws)
        for w, v in inputs.items():
            self.assign(w, v, count=False)
        for i in range(len(self.rows)):
            if self.unk[i] == 1:
                self.q.append(i)

    def assign(self, u, v, count=True):
        self.val[u] = v % P
        if count:
            self.stats['propagated'] += 0
        for j in self.by_wire[u]:
            self.unk[j] -= 1
            if self.unk[j] == 1:
                self.q.append(j)

    def parts(self, row, u_set):
        """for each LC: known part value and coefficients of unknown wires"""
        out = []
        for lc in row:
            rest = 0
            cu = {}
            for w, c in lc.items():
                if w in u_set:
                    cu[w] = c
                else:
                    rest = (rest + c * self.val[w]) % P
            out.append((rest, cu))
        return out

    def run(self):
        n = 0
        while self.q:
            i = self.q.popleft()
            if i in self.done or self.unk[i] != 1:
                continue
            row = self.rows[i]
            u = next(w for lc in row for w in lc if w and self.val[w] is None)
            (a0, ca), (b0, cb), (c0, cc) = self.parts(row, {u})
            ka, kb, kc = ca.get(u, 0), cb.get(u, 0), cc.get(u, 0)
            if ka * kb % P:
                continue
            k = (ka * b0 + kb * a0 - kc) % P
            if not k:
                continue
            self.done.add(i)
            self.assign(u, (c0 - a0 * b0) * pow(k, -1, P) % P)
            n += 1
        self.stats['propagated'] += n
        return n

    def hint_bits(self):
        n = 0
        for i, row in enumerate(self.rows):
            if i in self.done or self.unk[i] < 2:
                continue
            u_set = {w for lc in row for w in lc if w and self.val[w] is None}
            (a0, ca), (b0, cb), (c0, cc) = self.parts(row, u_set)
            # linear row with B (or A) a known constant: sum_u (coef) u = target
            if ca and cb:
                continue
            if cb or cc and ca:
                pass
            coef = {}
            if not cb:
                for w, c in ca.items():
                    coef[w] = (coef.get(w, 0) + b0 * c) % P
                for w, c in cc.items():
                    coef[w] = (coef.get(w, 0) - c) % P
                target = (c0 - a0 * b0) % P
            elif not ca:
                for w, c in cb.items():
                    coef[w] = (coef.get(w, 0) + a0 * c) % P
                for w, c in cc.items():
                    coef[w] = (coef.get(w, 0) - c) % P
                target = (c0 - a0 * b0) % P
            else:
                continue
            coef = {w: c for w, c in coef.items() if c}
            if len(coef) < 2 or set(coef) != u_set:
                continue
            for base in coef:
                inv = pow(coef[base], -1, P)
                ex = {}
                ok = True
                for w, c in coef.items():
                    e = POW2.get(c * inv % P)
                    if e is None or e in ex.values():
                        ok = False
                        break
                    ex[w] = e
                if ok:
                    break
            else:
                continue
            t = target * inv % P  # sum 2^e_w * bit_w = t
            top = max(ex.values())
            if t >= (1 << (top + 1)):
                continue
            if sorted(ex.values()) != list(range(top + 1)):
                continue
            for w, e in ex.items():
                self.assign(w, (t >> e) & 1)
            self.done.add(i)
            self.stats['bits'] += len(ex)
            n += 1
        return n

    def hint_free(self):
        n = 0
        for i, row in enumerate(self.rows):
            if i in self.done or self.unk[i] < 2:
                continue
            u_set = {w for lc in row for w in lc if w and self.val[w] is None}
            (a0, ca), (b0, cb), (c0, cc) = self.parts(row, u_set)
            if ca and cb:
                continue
            k = {}
            for w in u_set:
                k[w] = (ca.get(w, 0) * b0 + cb.get(w, 0) * a0 - cc.get(w, 0)) % P
            nz = [w for w in u_set if k[w]]
            if len(nz) != 1:
                continue
            u = nz[0]
            self.done.add(i)
            # the other unknown wires of this row have zero coefficient: they do not enter the equation
            self.assign(u, (c0 - a0 * b0) * pow(k[u], -1, P) % P)
            self.stats['free-row'] += 1
            n += 1
        return n

    def solve(self):
        while True:
            self.run()
            if all(v is not None for v in self.val):
                break
            if self.hint_bits() or self.hint_free():
                continue
            rest = [w for w, v in enumerate(self.val) if v is None]
            self.assign(rest[0], 0)
            self.stats['default-zero'] += 1
        return self.val


def write_wtns(vals, path):
    """snarkjs .wtns, version 2: section 1 (n8, prime, number of entries), section 2 (entries, 32 bytes LE)."""
    s1 = struct.pack('<I', 32) + P.to_bytes(32, 'little') + struct.pack('<I', len(vals))
    s2 = b''.join(v.to_bytes(32, 'little') for v in vals)
    out = b'wtns' + struct.pack('<II', 2, 2)
    for t, body in ((1, s1), (2, s2)):
        out += struct.pack('<IQ', t, len(body)) + body
    open(path, 'wb').write(out)


def main(argv):
    r = cmp.read_r1cs(argv[1])
    ins = [int(x) for x in json.load(open(argv[2]))['in']]
    nfix = r.nFixed
    assert len(ins) == nfix - r.nPubOut - 1, 'expected %d inputs, got %d' % (nfix - r.nPubOut - 1, len(ins))
    inputs = {r.nPubOut + 1 + i: v for i, v in enumerate(ins)}
    s = Solver(r, inputs)
    val = s.solve()
    bad = sem.satisfies(r, val)
    print('wires %d, rows %d; solver steps: %s' % (r.nWires, len(r.constraints), s.stats))
    print('every row holds: %s' % ('yes' if bad is None else 'NO (first violated row %d)' % bad))
    if bad is None and len(argv) > 4:
        ref = sem.read_wtns(argv[4])
        print('outputs equal the reference witness: %s' % (val[1:r.nPubOut + 1] == ref[1:r.nPubOut + 1]))
    if bad is None:
        write_wtns(val, argv[3])
        print('wrote', argv[3])
    return 0 if bad is None else 1


if __name__ == '__main__':
    sys.exit(main(sys.argv))
