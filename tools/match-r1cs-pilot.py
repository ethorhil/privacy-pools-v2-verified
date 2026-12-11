#!/usr/bin/env python3
"""Pilot analysis: how far is the copy's .r1cs from the deployed one, once the two ways in which
two compilers may legitimately differ are taken out?

Step 1: strict comparison (match-r1cs-compare.py) of the files as they are.
Step 2: apply to BOTH files the same reduction, which does what circom's --O1 does:
  (a) a linear row  A*B=C  in which A or B is a constant is rewritten as 0*0 = L  (L = a*B - C);
  (b) a row that says  x = y  (two wires, opposite coefficients, no constant) merges the two wires,
      a row that says  x = k  replaces x by the constant k; the row is dropped; repeat to a fixpoint.
      A wire of the interface (constant, outputs, inputs) is never replaced; if both wires of an
      equality are interface wires, the row stays. Rows that become 0 = 0 are dropped.
  Quadratic rows (A and B both non-constant) are untouched apart from the renaming.
  The reduction is applied to both files so that it cannot create a difference; the statistics say
  what it changed in each file. Then strict comparison again, with the header test relaxed to
  "same number of inputs" (the public/private split is reported, not compared).
The result "SAME after reduction" is a weaker statement than "SAME": the two files are then different
constraint systems (different wires, different rows), proved equivalent only by this reduction.
usage: match-r1cs-pilot.py A.r1cs B.r1cs [--sym-b B.sym]
"""
import importlib.util
import os
import sys
from collections import Counter

here = os.path.dirname(os.path.abspath(__file__))
spec = importlib.util.spec_from_file_location('cmp', os.path.join(here, 'match-r1cs-compare.py'))
cmp = importlib.util.module_from_spec(spec)
spec.loader.exec_module(cmp)
P = cmp.P


def merge(lc):
    m = {}
    for w, c in lc:
        m[w] = (m.get(w, 0) + c) % P
    return {w: c for w, c in m.items() if c}


def reduce_o1(r, inline=False, bits=os.environ.get("PP_NOBITS") is None):
    """returns (new R1CS, stats). The input is not modified."""
    nfix = r.nFixed
    parent = {}
    const = {}  # wire -> value, for wires replaced by a constant

    def find(w):
        while w in parent:
            w = parent[w]
        return w

    def subst(lc):
        out = {}
        for w, c in lc.items():
            w = find(w)
            if w in const:
                out[0] = (out.get(0, 0) + c * const[w]) % P
            else:
                out[w] = (out.get(w, 0) + c) % P
        return {w: c for w, c in out.items() if c}

    cons = [tuple(merge(lc) for lc in c) for c in r.constraints]
    stats = Counter()
    stats['rows in'] = len(cons)
    stats['wires in'] = r.nWires
    kept = [None] * len(cons)
    pending = list(range(len(cons)))
    first = True
    boolw = set()  # wires (ids as found at the time) with a row b*(b-1) = 0
    pow2 = {pow(2, e, P): e for e in range(253)}
    while True:
        progress = False
        nxt = []
        for i in pending:
            A, B, C = (subst(lc) for lc in cons[i])
            cons[i] = (A, B, C)
            ca = set(A) <= {0}
            cb = set(B) <= {0}
            if not (ca or cb):
                kept[i] = ('quad', cons[i])
                if bits and not C and len(A) <= 2 and len(B) <= 2:
                    bw = {w for w in list(A) + list(B) if w}
                    if len(bw) == 1:
                        b0 = next(iter(bw))
                        rts = set()
                        for lc in (A, B):
                            al = lc.get(b0, 0)
                            rts.add((-lc.get(0, 0)) * pow(al, -1, P) % P if al else None)
                        if rts == {0, 1}:
                            boolw.add(b0)
                nxt.append(i)
                continue
            a = A.get(0, 0) if ca else None
            b = B.get(0, 0) if cb else None
            if ca and cb:
                L = {0: a * b % P}
            elif ca:
                L = {w: a * c % P for w, c in B.items()}
            else:
                L = {w: b * c % P for w, c in A.items()}
            for w, c in C.items():
                L[w] = (L.get(w, 0) - c) % P
            L = {w: c for w, c in L.items() if c}
            if first:
                stats['linear rows in'] += 1
            if not L:
                stats['rows 0 = 0 dropped'] += 1
                kept[i] = None
                progress = True
                continue
            vars_ = [w for w in L if w != 0]
            if len(vars_) == 1:
                x = vars_[0]
                if x >= nfix:
                    const[x] = (-L.get(0, 0)) * pow(L[x], -1, P) % P
                    stats['wires set to a constant'] += 1
                    kept[i] = None
                    progress = True
                    continue
            if len(vars_) == 2 and L.get(0, 0) == 0:
                x, y = vars_
                if (L[x] + L[y]) % P == 0 and (x >= nfix or y >= nfix):
                    # keep the interface wire, or the lower id
                    if x >= nfix and y >= nfix:
                        keep, gone = (x, y) if x < y else (y, x)
                    else:
                        keep, gone = (x, y) if x < nfix else (y, x)
                    parent[gone] = keep
                    stats['wires merged (x = y)'] += 1
                    kept[i] = None
                    progress = True
                    continue
            kept[i] = ('lin', ({}, {}, L))
            nxt.append(i)
        first = False
        pending = nxt
        if bits and boolw:
            bcls = {find(b) for b in boolw}
            for i in pending:
                if kept[i] is None or kept[i][0] != 'lin':
                    continue
                L = kept[i][1][2]
                vs = [w for w in L if w != 0]
                if len(vs) < 2 or not all(w in bcls and w >= nfix for w in vs):
                    continue
                sol = None
                for w0 in vs:
                    s_inv = pow(L[w0], -1, P)
                    es = {}
                    for w in vs:
                        e = pow2.get(L[w] * s_inv % P)
                        if e is None or e in es.values():
                            es = None
                            break
                        es[w] = e
                    if es is None:
                        continue
                    N = (-L.get(0, 0)) * s_inv % P
                    if N >> (max(es.values()) + 1) == 0 and all(not (N >> e & 1) or e in es.values() for e in range(max(es.values()) + 1)):
                        sol = {w: N >> e & 1 for w, e in es.items()}
                        rest = N
                        for e in es.values():
                            rest &= ~(1 << e)
                        if rest:
                            sol = None
                    break
                if sol is not None:
                    for w, v in sol.items():
                        const[w] = v
                        stats['wires fixed by bit decomposition'] += 1
                    kept[i] = None
                    progress = True
        if not progress:
            break
    # (c) inline definitional product wires: a wire z that is the whole C side of exactly one quadratic row
    # and occurs in exactly one other row, a linear one, is replaced by its definition. Equivalence-preserving.
    inline_log = []  # (z, {wire: coef}) with z = sum coef*wire (wire 0 = constant), in elimination order
    occ = {}
    for i, k in enumerate(kept):
        if k is not None:
            for lc in k[1]:
                for w in lc:
                    if w >= nfix:
                        occ.setdefault(w, set()).add(i)
    changed = inline
    while changed:
        changed = False
        for i, k in enumerate(kept):
            if k is None or k[0] != 'quad':
                continue
            A, B, C = k[1]
            if len(C) != 1:
                continue
            z, cz = next(iter(C.items()))
            if z < nfix or z in A or z in B or len(occ.get(z, ())) != 2:
                continue
            j = next(x for x in occ[z] if x != i)
            if kept[j] is None or kept[j][0] != 'lin' or z not in kept[j][1][2]:
                continue
            L = kept[j][1][2]
            R = {w: (-c * pow(L[z], -1, P)) % P for w, c in L.items() if w != z}  # z = sum R
            newC = {w: c * cz % P for w, c in R.items() if c * cz % P}
            kept[i] = ('quad', (A, B, newC))
            kept[j] = None
            occ.pop(z)
            for w in R:
                if w >= nfix:
                    occ[w].discard(j)
                    occ[w].add(i)
            inline_log.append((z, R))
            stats['product wires inlined'] += 1
            changed = True
    out = [kept[i][1] for i in range(len(cons)) if kept[i] is not None]
    # renumber the surviving internal wires in increasing order
    used = sorted({w for c in out for lc in c for w in lc if w >= nfix})
    ren = {w: nfix + k for k, w in enumerate(used)}
    new = cmp.R1CS()
    new.n8, new.prime = r.n8, r.prime
    new.nPubOut = r.nPubOut
    new.nPubIn = r.nPubIn + r.nPrvIn  # split not compared
    new.nPrvIn = 0
    new.nWires = nfix + len(used)
    new.nLabels = new.nWires
    new.wire2label = list(range(new.nWires))
    new.constraints = [tuple([(ren.get(w, w), c) for w, c in lc.items()] for lc in cn) for cn in out]
    new.inline_log = inline_log
    new.alias = {}  # orig internal wire -> ('c', constant) | ('i', interface wire it was merged into) | ('r', reduced wire id) | ('u', None)
    for w in range(nfix, r.nWires):
        rep = find(w)
        new.alias[w] = ('c', const[rep]) if rep in const else (('i', rep) if rep < nfix else (('r', ren[rep]) if rep in ren else ('u', None)))
    new.src = {ren[w]: w for w in used}  # new internal wire id -> a wire of the input file with the same value
    stats['rows out'] = len(out)
    stats['wires out'] = new.nWires
    stats['quadratic rows out'] = sum(1 for k in kept if k and k[0] == 'quad')
    stats['linear rows out'] = sum(1 for k in kept if k and k[0] == 'lin')
    return new, stats


def main(argv):
    pos = [a for a in argv[1:] if not a.startswith('--')]
    names_b = cmp.read_sym(argv[argv.index('--sym-b') + 1]) if '--sym-b' in argv else None
    if '--sym-b' in argv:
        pos.remove(argv[argv.index('--sym-b') + 1])
    ra, rb = cmp.read_r1cs(pos[0]), cmp.read_r1cs(pos[1])
    print('file 1 (copy):     %s\nfile 2 (deployed): %s' % (pos[0], pos[1]))
    print('\n== Step 1: strict comparison of the files as they are')
    res1, _ = cmp.compare(ra, rb, None, names_b)
    print('step 1: ' + res1.upper())
    print('\n== Step 2: the same reduction applied to both, then strict comparison')
    xa, sa = reduce_o1(ra)
    xb, sb = reduce_o1(rb)
    for nm, s in (('file 1 (copy)', sa), ('file 2 (deployed)', sb)):
        print('reduction of %s: ' % nm + ', '.join('%s %d' % (k, v) for k, v in s.items()))
    print('inputs: file 1 has %d public + %d private, file 2 has %d public + %d private (split not compared)' % (
        ra.nPubIn, ra.nPrvIn, rb.nPubIn, rb.nPrvIn))
    res2, pi = cmp.compare(xa, xb, None, None)
    if res2 == 'different' and xa.nWires != xb.nWires:
        print('\n-- sizes differ; diagnostic comparison that ignores the sizes, to show where:')
        cmp.compare(xa, xb, None, None, True, None, True)
    print('step 2: ' + res2.upper() + ' (after reduction)')
    return {'same': 0, 'different': 1, 'undecided': 2}[res2]


if __name__ == '__main__':
    sys.exit(main(sys.argv))
