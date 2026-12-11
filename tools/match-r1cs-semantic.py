#!/usr/bin/env python3
"""M4, semantic mode: are two .r1cs files equivalent up to helper wires and the way relations are written?

Meaning of the verdict "EQUIVALENT UP TO HELPER WIRES" (every part is checked exactly by this program):
  1. Both files are reduced the same way (as circom --O1 does: x = y merges, x = k substitutes, linear rows rewritten as
     0*0 = L; see match-r1cs-pilot.py). Interface wires (constant, outputs, inputs) are identified by id.
  2. A set of "common" internal wires and a bijection between them are PROPOSED by honest witnesses of both files (K inputs,
     the i-th witness of each file from the same inputs): wires with equal value vectors; then, among the rest, wires whose
     value vectors are proportional (v_A = lam * v_B, lam constant: lam is then applied to every use of that wire of file 1);
     wires tied by value (same value in every witness) are paired by search over the pairings. The proposal is untrusted.
  3. Wires of either file without a counterpart are "helpers". The linear rows of each file are brought to reduced row
     echelon form over the common wires with the helpers as the leading columns, in one common column order. Required:
     every helper is determined (it is a pivot and its row mentions no other helper), and the rows that involve only common
     wires and the constant are the same in both files (same linear space over the common wires).
  4. Every quadratic row (A and B both non-constant) has its A, B and C sides reduced modulo that basis (so helpers are
     replaced by their definitions and the representation of the linear space does not matter). Required: no helper is left,
     and the quadratic rows of file 1, renamed, equal those of file 2 as a multiset (swap of A and B and one scale factor
     per side allowed, as in match-r1cs-compare.py).
Then the two systems accept exactly the same assignments of the common wires (which include the outputs and all inputs),
and each such assignment extends in exactly one way to the helper wires of each file. This is NOT the same as an identical
file: the two proving keys differ.
Limits: the proposal in step 2 depends on the witnesses (too few witnesses leave wires tied; a wire that is a function of
the inputs but always equal to another one cannot be told apart by value); a failure is then reported as DIFFERENT although
the systems might be equivalent. A verdict of EQUIVALENT does not depend on the witnesses, only on the exact checks.

usage: match-r1cs-semantic.py A.r1cs B.r1cs --wit-a a1.wtns [a2.wtns ..] --wit-b b1.wtns [b2.wtns ..]
(the i-th witness of A and of B must come from the same inputs)
exit: 0 equivalent, 1 different, 2 error
"""
import importlib.util
import os
import struct
import sys
from collections import Counter, defaultdict

here = os.path.dirname(os.path.abspath(__file__))
LOCAL_SEARCH_SECONDS = int(os.environ.get('PP_SEARCH_SECONDS', 3600))


def load(name, fn):
    sp = importlib.util.spec_from_file_location(name, os.path.join(here, fn))
    m = importlib.util.module_from_spec(sp)
    sp.loader.exec_module(m)
    return m


pilot = load('pilot', 'match-r1cs-pilot.py')
cmp = pilot.cmp
P = cmp.P


def read_wtns(path):
    d = open(path, 'rb').read()
    assert d[:4] == b'wtns'
    n = struct.unpack('<I', d[8:12])[0]
    p = 12
    secs = {}
    for _ in range(n):
        t, l = struct.unpack('<IQ', d[p:p + 12])
        secs[t] = (p + 12, l)
        p += 12 + l
    o, _ = secs[1]
    n8 = struct.unpack('<I', d[o:o + 4])[0]
    nw = struct.unpack('<I', d[o + 4 + n8:o + 8 + n8])[0]
    o, _ = secs[2]
    return [int.from_bytes(d[o + i * n8:o + (i + 1) * n8], 'little') for i in range(nw)]


def satisfies(r, w):
    ev = lambda lc: sum(c * w[i] for i, c in lc) % P
    for k, (a, b, c) in enumerate(r.constraints):
        if ev(a) * ev(b) % P != ev(c):
            return k
    return None


def rref(rows, order):
    """Reduced row echelon form. rows: list of dict col->coef; order: dict col -> position (leftmost = pivot).
    Returns dict pivot_col -> row (pivot coefficient 1; pivot columns occur only in their own row).
    Uses an inverted index so that adding a pivot touches only the pivot rows that contain its column."""
    piv = {}
    inv = defaultdict(set)  # column -> set of pivot columns whose row contains it
    for row in rows:
        row = dict(row)
        for c in [c for c in row if c in piv]:
            f = row.get(c)
            if not f:
                continue
            for k, v in piv[c].items():
                nv = (row.get(k, 0) - f * v) % P
                if nv:
                    row[k] = nv
                else:
                    row.pop(k, None)
        if not row:
            continue
        pc = min(row, key=lambda c: order[c])
        inx = pow(row[pc], -1, P)
        row = {k: v * inx % P for k, v in row.items()}
        for c2 in list(inv.get(pc, ())):
            r2 = piv[c2]
            f = r2[pc]
            for k, v in row.items():
                nv = (r2.get(k, 0) - f * v) % P
                if nv:
                    if k not in r2:
                        inv[k].add(c2)
                    r2[k] = nv
                else:
                    if k in r2:
                        inv[k].discard(c2)
                    r2.pop(k, None)
        piv[pc] = row
        for k in row:
            inv[k].add(pc)
    return piv


def eliminate(rows, elim):
    """Sparse Gaussian elimination of the columns in `elim` from linear rows (dicts col->coef).
    Returns (defs, residual): defs[z] = row with z coefficient 1 and only non-eliminated columns (and free
    eliminable columns) otherwise, meaning z + sum(row others) = 0; residual = rows without any pivot column.
    Columns of `elim` that no row can pivot on are left alone (free)."""
    rows = [dict(r) for r in rows]
    alive = set(range(len(rows)))
    colrows = defaultdict(set)
    for i, r in enumerate(rows):
        for c in r:
            if c in elim:
                colrows[c].add(i)
    order = sorted(colrows, key=lambda c: (len(colrows[c]), c))
    defs, seq = {}, []
    for z in order:
        rs = colrows.get(z)
        if not rs:
            continue
        pi = min(rs, key=lambda i: (len(rows[i]), i))
        prow = rows[pi]
        inx = pow(prow[z], -1, P)
        prow = {k: v * inx % P for k, v in prow.items()}
        alive.discard(pi)
        for c in rows[pi]:
            if c in elim:
                colrows[c].discard(pi)
        for i in list(rs):
            f = rows[i][z]
            for k, v in prow.items():
                nv = (rows[i].get(k, 0) - f * v) % P
                if nv:
                    if k not in rows[i] and k in elim:
                        colrows[k].add(i)
                    rows[i][k] = nv
                else:
                    if k in rows[i] and k in elim:
                        colrows[k].discard(i)
                    rows[i].pop(k, None)
        defs[z] = prow
        seq.append(z)
        rows[pi] = {}
    for z in reversed(seq):  # back-substitute later pivots
        row = defs[z]
        for z2 in [c for c in row if c != z and c in defs]:
            f = row.pop(z2)
            for k, v in defs[z2].items():
                if k == z2:
                    continue
                nv = (row.get(k, 0) - f * v) % P
                if nv:
                    row[k] = nv
                else:
                    row.pop(k, None)
    residual = [rows[i] for i in sorted(alive) if rows[i]]
    return defs, residual


def canonical(x):
    """Rewrite a reduced system over its anchors. Anchors: interface wires and every wire in an A or B side of a
    quadratic row. Every other wire that occurs in a linear row is eliminated; quadratic C sides are rewritten with
    the definitions; the linear rows become the residual rows. The wires and their ids are those of x."""
    nfix = x.nFixed
    def is_quad(c):
        return any(w for w, _ in c[0]) and any(w for w, _ in c[1])
    quad = [c for c in x.constraints if is_quad(c)]
    lin = [dict(c[2]) for c in x.constraints if not is_quad(c)]
    anchors = {w for c in quad for lc in c[:2] for w, _ in lc}
    elim = {w for r in lin for w in r if w >= nfix and w not in anchors}
    defs, residual = eliminate(lin, elim)
    newq = []
    for A, B, C in quad:
        d = {}
        for w, c in C:
            if w in defs:
                for k, v in defs[w].items():
                    if k != w:
                        d[k] = (d.get(k, 0) - c * v) % P
            else:
                d[w] = (d.get(w, 0) + c) % P
        newq.append((list(A), list(B), [(w, c) for w, c in d.items() if c]))
    y = cmp.R1CS()
    y.__dict__.update({k: v for k, v in x.__dict__.items() if k != 'constraints'})
    y.constraints = newq + [([], [], list(r.items())) for r in residual]
    y.eliminated = len(defs)
    return y


def show(lc, rname=None):
    return ' + '.join('%s*w%d' % (v if v < P // 2 else v - P, w) for w, v in sorted(lc.items(), key=lambda t: t[0]))[:240]


def analyse(ra, rb, wa, wb, verbose=True, ctx=None):
    say = print if verbose else (lambda *a, **k: None)
    if (ra.nPubOut, ra.nPubIn + ra.nPrvIn) != (rb.nPubOut, rb.nPubIn + rb.nPrvIn):
        say('FIRST DIFFERENCE: interface sizes differ: outputs %d/%d, inputs %d/%d' % (ra.nPubOut, rb.nPubOut, ra.nPubIn + ra.nPrvIn, rb.nPubIn + rb.nPrvIn))
        return 'different'
    nfix = ra.nFixed
    for nm, r, ws in (('file 1', ra, wa), ('file 2', rb, wb)):
        for i, w in enumerate(ws):
            bad = satisfies(r, w)
            if bad is not None:
                say('ERROR: witness %d does not satisfy %s (row %d); nothing to compare' % (i, nm, bad))
                return 'error'
    for i in range(len(wa)):
        if wa[i][:nfix] != wb[i][:nfix]:
            say('FIRST DIFFERENCE: witness %d: interface wire values differ between the files' % i)
            return 'different'
    if os.environ.get('PP_IMPLIED'):
        # Wires that EACH file implies to be constants (bits of small decompositions: the 6-bit range check of a depth and the LessThan bits
        # of the depth check force the top bit of one to 0 and of the other to 1) are tied by value across gadgets and cannot be paired by structure.
        # They are found in each file separately, by exhaustive enumeration of the boolean solutions of the linear relations among a bit cluster (interface
        # wires free); a wire that is the same constant in every solution is implied constant by that file's own rows. The row w = k is then added
        # to that file (same solution set), and both files are reduced and compared as before. Nothing about the other file is used.
        import itertools
        def implied_consts(r, tag):
            x0, _ = pilot.reduce_o1(r)
            nfx = r.nFixed; bools = set()
            for c in x0.constraints:
                for a, b in ((c[0], c[1]), (c[1], c[0])):
                    if len(a) == 1 and a[0][1] == 1 and not c[2] and len(b) == 2 and sorted(b) == sorted([(0, P - 1), (a[0][0], 1)]):
                        bools.add(a[0][0])
            rels = [dict(c[2]) for c in x0.constraints if not c[0] and not c[1] and c[2]]
            ok = lambda w: w == 0 or w in bools or (r.nPubOut < w < nfx)
            # eliminate the intermediate wires: a wire that is neither boolean nor interface nor the constant, occurs in no quadratic row and in
            # exactly two linear rows is substituted out (the two rows are combined); repeated. The combined rows are consequences of the file's rows.
            quadw = {w for c in x0.constraints if (c[0] and c[1]) for lc in c for w, _ in lc}
            occ = defaultdict(set)
            rows_ = dict(enumerate(rels))
            for i, d in rows_.items():
                for w in d:
                    occ[w].add(i)
            nxt = len(rows_)
            todo = [w for w in occ if not ok(w) and w not in quadw and len(occ[w]) == 2]
            while todo:
                w = todo.pop()
                if ok(w) or w in quadw or len(occ[w]) != 2:
                    continue
                i, j = sorted(occ[w])
                d1, d2 = rows_[i], rows_[j]
                f = d1[w] * pow(d2[w], -1, P) % P
                nd = dict(d1)
                for k, v in d2.items():
                    nv = (nd.get(k, 0) - f * v) % P
                    if nv:
                        nd[k] = nv
                    else:
                        nd.pop(k, None)
                for k in d1:
                    occ[k].discard(i)
                for k in d2:
                    occ[k].discard(j)
                del rows_[i], rows_[j]
                if nd:
                    rows_[nxt] = nd
                    for k in nd:
                        occ[k].add(nxt)
                    for k in nd:
                        if not ok(k) and k not in quadw and len(occ[k]) == 2:
                            todo.append(k)
                    nxt += 1
            rels = [d for d in rows_.values() if all(ok(w) for w in d)]
            parent = {}
            def find(a):
                while parent.setdefault(a, a) != a:
                    parent[a] = parent[parent[a]]; a = parent[a]
                return a
            for d in rels:
                bs = [w for w in d if w != 0]
                for w in bs[1:]:
                    parent[find(w)] = find(bs[0])
            comps = {}
            for w in bools:
                comps.setdefault(find(w), []).append(w)
            out = {}
            if os.environ.get('PP_IMPLIED_DEBUG'):
                from collections import Counter as C_
                print('  %s: %d booleans, %d candidate relations, component sizes %s' % (tag, len(bools), len(rels), sorted(C_(len(c) for c in comps.values()).items())))
                big = [c for c in comps.values() if 10 <= len(c) <= 40][:3]
                for c in big:
                    cs_ = set(c); rs_ = [d for d in rels if any(w in cs_ for w in d)]
                    print('   comp of %d bits, %d relations, interface wires %s, e.g. %s' % (len(c), len(rs_), sorted({w for d in rs_ for w in d if w != 0 and w not in bools}), rs_[0] if rs_ else None))
            for comp in comps.values():
                cs = set(comp)
                rs = [d for d in rels if any(w in cs for w in d)]
                ifs = sorted({w for d in rs for w in d if w != 0 and w not in bools})
                if len(comp) > 16 or len(ifs) > 2 or not rs:
                    continue
                sols = []
                comp = sorted(comp)
                for bits in itertools.product((0, 1), repeat=len(comp)):
                    val = dict(zip(comp, bits)); val[0] = 1
                    # interface wires: solve from the first relation that contains exactly one unknown interface wire, then check the rest
                    unk = [w for w in ifs]
                    good = True
                    asg = dict(val)
                    changed = True
                    pend = list(rs)
                    while pend and good:
                        prog = False
                        for d in list(pend):
                            u = [w for w in d if w not in asg]
                            if not u:
                                if sum(v * asg[w] for w, v in d.items()) % P:
                                    good = False
                                pend.remove(d); prog = True
                            elif len(u) == 1:
                                rest = sum(v * asg[w] for w, v in d.items() if w in asg) % P
                                asg[u[0]] = (-rest * pow(d[u[0]], -1, P)) % P
                                pend.remove(d); prog = True
                        if not prog:
                            break
                    if good and not pend:
                        sols.append(bits)
                if sols:
                    for j, w in enumerate(comp):
                        vs = {sol[j] for sol in sols}
                        if len(vs) == 1:
                            out[x0.src[w]] = vs.pop()
            print('%s: %d implied-constant wires found (by enumeration of bit clusters; %d clusters examined)' % (tag, len(out), len(comps)))
            return out
        for tag, r in (('file 1', ra), ('file 2', rb)):
            ic = implied_consts(r, tag)
            r.constraints = list(r.constraints) + [([], [], [(w, 1), (0, (-k) % P)]) for w, k in sorted(ic.items())]
            print('  %s: values of the added constants: %s' % (tag, dict(Counter(ic.values()))))
            for i, w in enumerate(wa if tag == 'file 1' else wb):
                bad = satisfies(r, w)
                if bad is not None:
                    say('ERROR: witness %d violates an implied constant of %s (row %d): the enumeration is wrong' % (i, tag, bad))
                    return 'error'
        if os.environ.get('PP_IMPLIED_ONLY'):
            return 'different'
    xa, sa = pilot.reduce_o1(ra)
    xb, sb = pilot.reduce_o1(rb)
    say('reduction file 1: ' + ', '.join('%s %d' % kv for kv in sa.items()))
    say('reduction file 2: ' + ', '.join('%s %d' % kv for kv in sb.items()))
    # 2. proposal of common wires by value vectors
    def used_of(x):
        return {w for c in x.constraints for lc in c for w, _ in lc if w >= nfix}
    usedA, usedB = used_of(xa), used_of(xb)
    def vecs(x, ws, used):
        d = defaultdict(list)
        for nw, orig in x.src.items():
            if nw in used:
                d[tuple(w[orig] for w in ws)].append(nw)
        return d
    va, vb = vecs(xa, wa, usedA), vecs(xb, wb, usedB)
    pi = {}
    ambiguous = 0
    for v, la in va.items():
        lb = vb.get(v)
        if lb is None:
            continue
        if len(la) == 1 and len(lb) == 1:
            pi[la[0]] = lb[0]
        else:
            ambiguous += len(la)
    # stage 2: among the wires left over, match those whose value vectors are proportional (v_A = lam * v_B for one
    # constant lam, e.g. an inverse written with the opposite sign). lam is applied wherever a wire of file 1 is translated.
    lam = {}
    def normalised(vec):
        i0 = next((i for i, x in enumerate(vec) if x), None)
        if i0 is None:
            return None, 1
        inv0 = pow(vec[i0], -1, P)
        return tuple(x * inv0 % P for x in vec), vec[i0]
    leftA = [w for w in usedA if w not in pi and w >= nfix]
    matchedB = set(pi.values())
    leftB = [w for w in usedB if w not in matchedB and w >= nfix]
    na_, nb_ = defaultdict(list), defaultdict(list)
    for w in leftA:
        k, sc = normalised(tuple(x[xa.src[w]] for x in wa))
        if k is not None:
            na_[k].append((w, sc))
    for w in leftB:
        k, sc = normalised(tuple(x[xb.src[w]] for x in wb))
        if k is not None:
            nb_[k].append((w, sc))
    for k, la in na_.items():
        lb = nb_.get(k)
        if lb and len(la) == 1 and len(lb) == 1:
            (a_, sa_), (b_, sb_) = la[0], lb[0]
            pi[a_] = b_
            lam[a_] = sa_ * pow(sb_, -1, P) % P
    n_scaled = sum(1 for a_ in lam if lam[a_] != 1)
    if lam:
        say('wires matched up to a constant factor (not equal in value): %d' % n_scaled)
    # wires whose value vectors coincide with other wires (e.g. two hashers fed the same input): pair them by
    # structure. Strict colour refinement of the A/B skeleton of the quadratic rows, seeded with the unique matches
    # and the value classes; only singletons after refinement are added. The exact checks below decide anyway.
    amb = [(la, vb[v], v) for v, la in va.items() if v in vb and len(la) == len(vb[v]) and len(la) > 1]
    n_amb = sum(len(a) for a, _, _ in amb)
    if amb:
        def skeleton(x, seeds):
            sk = cmp.R1CS()
            sk.__dict__.update({k: v for k, v in x.__dict__.items() if k not in ('constraints', 'src', 'alias', 'inline_log')})
            sk.constraints = [(c[0], c[1], []) for c in x.constraints if any(w for w, _ in c[0]) and any(w for w, _ in c[1])]
            return cmp.Side(sk, seeds)
        sa, sb = {}, {}
        for k, (x, y) in enumerate(pi.items()):
            sa[x] = sb[y] = hash(('m', k))
        for a_, b_, v in amb:
            for w in a_:
                sa[w] = hash(('v', hash(v)))
            for w in b_:
                sb[w] = hash(('v', hash(v)))
        A_, B_ = skeleton(xa, sa), skeleton(xb, sb)
        st_, _ = cmp.refine_pair(A_, B_)
        if st_ == 'equal':
            ga, gb = defaultdict(list), defaultdict(list)
            for a_, b_, v in amb:
                for w in a_:
                    ga[A_.wcol[w]].append(w)
                for w in b_:
                    gb[B_.wcol[w]].append(w)
            for c_, xs in ga.items():
                if len(xs) == 1 and len(gb.get(c_, [])) == 1:
                    pi[xs[0]] = gb[c_][0]
        say('wires tied by value: %d; paired by structure: %d' % (n_amb, sum(1 for a_, b_, v in amb for w in a_ if w in pi)))
    info_dumped = []
    def finish(pi, say, info=None):
        commonA = set(pi)
        commonB = set(pi.values())
        exA = sorted(w for w in usedA if w not in commonA)
        exB = sorted(w for w in usedB if w not in commonB)
        say('common internal wires proposed by value: %d; only in file 1 (helpers): %d; only in file 2: %d; ambiguous by value: %d' % (len(pi), len(exA), len(exB), ambiguous))
        full = dict(pi)
        # 3. quadratic rows
        def is_quad(c):
            return any(w for w, _ in c[0]) and any(w for w, _ in c[1])
        qa = [c for c in xa.constraints if is_quad(c)]
        qb = [c for c in xb.constraints if is_quad(c)]
        exa_set, exb_set = set(exA), set(exB)
        # 4 and 5. linear rows with helper wires eliminated
        def project(x, helpers, toB, lamx):
            rows = [dict(c[2]) for c in x.constraints if not is_quad(c)]
            # columns: helpers first (by id), then common/interface in file-2 numbering, constant last
            def col(w):
                if w == 0:
                    return ('z', 0)
                if w < nfix:
                    return ('c', w)
                if w in helpers:
                    return ('h', w)
                return ('c', toB(w))
            crow = []
            for r in rows:
                d = {}
                for w, v in r.items():
                    k = col(w)
                    if k[0] == 'c' and w >= nfix:
                        v = v * lamx.get(w, 1) % P
                    d[k] = (d.get(k, 0) + v) % P
                crow.append({k: v for k, v in d.items() if v})
            cols = {k for r in crow for k in r}
            order = {k: i for i, k in enumerate(sorted(cols, key=lambda k: ({'h': 0, 'c': 1, 'z': 2}[k[0]], k[1])))}
            return rref(crow, order), len(rows)
        pa, na = project(xa, exa_set, lambda w: pi[w], lam)
        pb, nb = project(xb, exb_set, lambda w: w, {})
        def split(piv, helpers_tag='h'):
            hp = {c: r for c, r in piv.items() if c[0] == 'h'}
            cp = {c: r for c, r in piv.items() if c[0] != 'h'}
            return hp, cp
        ha, ca = split(pa)
        hb, cb = split(pb)
        if info is not None and info.get('want_sig'):
            # helpers that are determined by the matched wires alone: the row that determines them, as a signature
            def sigs(hp):
                return {c[1]: tuple(sorted((k, v) for k, v in r.items() if k != c)) for c, r in hp.items() if all(k[0] != 'h' or k == c for k in r)}
            info['sigA'], info['sigB'] = sigs(ha), sigs(hb)
        def reduce_C(C, mapw, piv, helpers, lamx):
            d = {}
            for w, c in C:
                if w == 0:
                    k = ('z', 0)
                elif w < nfix:
                    k = ('c', w)
                elif w in helpers:
                    k = ('h', w)
                else:
                    k = ('c', mapw(w))
                    c = c * lamx.get(w, 1) % P
                d[k] = (d.get(k, 0) + c) % P
            for k in [k for k in d if k in piv]:
                f = d.get(k, 0)
                if not f:
                    continue
                for k2, v in piv[k].items():
                    nv = (d.get(k2, 0) - f * v) % P
                    if nv:
                        d[k2] = nv
                    else:
                        d.pop(k2, None)
            if any(k[0] == 'h' for k in d):
                return None
            return [(0 if k[0] == 'z' else k[1], v) for k, v in d.items() if v]
        if info is not None:
            info['redA'] = lambda lc: reduce_C(lc, lambda w: pi[w], pa, exa_set, lam)
            info['redB'] = lambda lc: reduce_C(lc, lambda w: w, pb, exb_set, {})
        ok = True
        for nm, helpers, hp in (('file 1', exA, ha), ('file 2', exB, hb)):
            missing = [w for w in helpers if ('h', w) not in hp]
            if info is not None:
                info['miss' + ('A' if nm == 'file 1' else 'B')] = set(missing)
            mixed = [c for c, r in hp.items() if any(k[0] == 'h' and k != c for k in r)]
            if missing or mixed:
                say('FIRST DIFFERENCE: in %s, %d helper wire(s) are not determined by the common wires (%d without pivot, %d depend on another helper)' % (nm, len(missing) + len(mixed), len(missing), len(mixed)))
                ok = False
                say('  wires without pivot (reduced ids, first 40): %s' % sorted(missing)[:40])
                if os.environ.get('PP_DUMP'):
                    xx = xa if nm == 'file 1' else xb
                    for w in sorted(missing)[:int(os.environ['PP_DUMP'])]:
                        n_ = 0
                        for c in xx.constraints:
                            if any(u == w for lc in c for u, _ in lc) and n_ < 4:
                                n_ += 1
                                say('    DUMP %s wire %d (orig %d, value %s): %s' % (nm, w, xx.src[w], wa[0][xx.src[w]] if nm == 'file 1' else wb[0][xx.src[w]], ' * '.join('(%s)' % ' + '.join('%s*%s%s' % (v if v < P // 2 else v - P, 'p' if (u in pi if nm == 'file 1' else u in set(pi.values())) else ('h' if u in (exa_set if nm == 'file 1' else exb_set) else 'i'), (pi.get(u, u) if nm == 'file 1' else u)) for u, v in lc[:8]) for lc in c)[:400]))
        if not ok:
            return 'different'
        say('helper wires: all %d of file 1 and all %d of file 2 are determined by the common wires through linear rows' % (len(exA), len(exB)))
        if ca != cb:
            only_a = [c for c in ca if c not in cb or ca[c] != cb[c]]
            only_b = [c for c in cb if c not in ca or ca.get(c) != cb[c]]
            if info is not None:
                info['rank'] = -(len(only_a) + len(only_b))
                info['score'] = len(only_a) + len(only_b)
                info['wires'] = {k[1] for c in only_a for k in ca[c] if k[0] == 'c'} | {k[1] for c in only_b for k in cb[c] if k[0] == 'c'}
            say('FIRST DIFFERENCE: linear relations among the common wires differ: %d reduced row(s) of file 1 not in file 2, %d of file 2 not in file 1 (ranks %d vs %d)' % (len(only_a), len(only_b), len(ca), len(cb)))
            for c in only_a[:2]:
                say('  file 1 (common-wire numbering = file 2): ' + ' + '.join('%s*%s%d' % (v if v < P // 2 else v - P, k[0], k[1]) for k, v in sorted(ca[c].items()))[:240])
            for c in only_b[:2]:
                say('  file 2: ' + ' + '.join('%s*%s%d' % (v if v < P // 2 else v - P, k[0], k[1]) for k, v in sorted(cb[c].items()))[:240])
            if os.environ.get('PP_NAMES'):
                # the differing relations in full, in each file's own names: deployed original wire id and .sym name (PP_NAMES = path of the .sym), copy original wire id
                sym = {}
                for ln in open(os.environ['PP_NAMES']):
                    f_ = ln.rstrip().split(',', 3)
                    if len(f_) == 4 and int(f_[1]) >= 0:
                        sym.setdefault(int(f_[1]), f_[3])   # second column = wire number in the r1cs, as match-helper-names.py
                invpi = {y: x for x, y in pi.items()}
                def nm2(k):
                    if k[0] == 'z':
                        return 'const'
                    o = xb.src.get(k[1], k[1]) if k[1] >= nfix else k[1]
                    return 'd%d=%s' % (o, sym.get(o, '?'))
                def nm1(k):
                    if k[0] == 'z':
                        return 'const'
                    if k[1] < nfix:
                        return 'i%d' % k[1]
                    x_ = invpi.get(k[1])
                    return 'c%d' % xa.src[x_] if x_ is not None else '?%d' % k[1]
                for tag_, rows_, ca_ in (('COPY residual relation (copy original wire ids; common numbering file 2)', only_a, ca), ('DEPLOYED residual relation (deployed original ids, .sym names)', only_b, cb)):
                    for c in rows_:
                        say(tag_)
                        for k, v in sorted(ca_[c].items(), key=lambda t: t[0][1]):
                            say('   %s * %s   [common id %s]' % (v if v < P // 2 else v - P, nm1(k) if tag_.startswith('COPY') else nm2(k), k[1]))
            return 'different'
        if ctx is not None:
            ctx.update(xa=xa, xb=xb, pi=pi, hb=hb, exB=exB, lam=lam)
        say('linear relations among the common wires: rank %d in both, reduced row echelon forms equal (file 1 had %d linear rows, file 2 had %d)' % (len(ca), na, nb))
        # 3b. quadratic rows, with each C side reduced modulo the (now verified equal) linear space over the common wires,
        # so that the representation chosen by the elimination does not matter
        qa2 = [tuple(reduce_C(lc, lambda w: pi[w], pa, exa_set, lam) for lc in c) for c in qa]
        qb2 = [tuple(reduce_C(lc, lambda w: w, pb, exb_set, {}) for lc in c) for c in qb]
        left = [c for c in qa2 + qb2 if any(lc is None for lc in c)]
        if left:
            say('FIRST DIFFERENCE: %d quadratic row(s) mention a helper wire that the linear rows do not determine' % len(left))
            return 'different'
        qa, qb = qa2, qb2
        cx = Counter(cmp.cons_key(c) for c in qa)
        cy = Counter(cmp.cons_key(c) for c in qb)
        if cx != cy:
            dx, dy = cx - cy, cy - cx
            if info is not None:
                ka, kb = set(dx), set(dy)
                info['score'] = sum(dx.values()) + sum(dy.values())
                info['rank'] = (-info['score']) if os.environ.get('PP_NOSTAGE') else 10 ** 6 - info['score']
                info['wires'] = {w for c in qa if cmp.cons_key(c) in ka for lc in c for w, _ in lc if w >= nfix} | \
                    {w for c in qb if cmp.cons_key(c) in kb for lc in c for w, _ in lc if w >= nfix}
            say('FIRST DIFFERENCE: quadratic rows differ under the matching: %d only in file 1, %d only in file 2 (of %d / %d)' % (sum(dx.values()), sum(dy.values()), len(qa), len(qb)))
            for k in list(dx)[:2]:
                c = next(c for c in qa if cmp.cons_key(c) == k)
                say('  file 1: ' + ' * '.join('(%s)' % show(dict(lc)) for lc in c[:2]) + ' = (%s)' % show(dict(c[2])))
            for k in list(dy)[:2]:
                c = next(c for c in qb if cmp.cons_key(c) == k)
                say('  file 2: ' + ' * '.join('(%s)' % show(dict(lc)) for lc in c[:2]) + ' = (%s)' % show(dict(c[2])))
            if os.environ.get('PP_NAMES'):
                sym = {}
                for ln in open(os.environ['PP_NAMES']):
                    f_ = ln.rstrip().split(',', 3)
                    if len(f_) == 4 and int(f_[1]) >= 0:
                        sym.setdefault(int(f_[1]), f_[3])
                invpi = {y: x for x, y in pi.items()}
                def nmw(w, side):
                    if w == 0:
                        return '1'
                    if w < nfix:
                        return 'I%d' % w
                    if side == 2:
                        o = xb.src.get(w, w)
                        return 'd%d:%s' % (o, sym.get(o, '?'))
                    x_ = invpi.get(w)
                    return 'c%d' % xa.src[x_] if x_ is not None else '?%d' % w
                def pr(c, side):
                    return ' * '.join('(%s)' % ' + '.join('%s*%s' % ((v if v < P // 2 else v - P), nmw(w, side)) for w, v in lc[:int(os.environ.get('PP_NAMES_TERMS', 12))]) for lc in c[:2]) + ' = (%s)' % ' + '.join('%s*%s' % ((v if v < P // 2 else v - P), nmw(w, side)) for w, v in c[2][:int(os.environ.get('PP_NAMES_TERMS', 12))])
                if os.environ.get('PP_ROWDIFF') and len(dx) == 1 and len(dy) == 1:
                    ca_row = next(c for c in qa if cmp.cons_key(c) == next(iter(dx)))
                    cb_row = next(c for c in qb if cmp.cons_key(c) == next(iter(dy)))
                    for side_i in range(3):
                        la, lb = dict(ca_row[side_i]), dict(cb_row[side_i])
                        if not la or not lb:
                            continue
                        # scale so that the lowest common wire id has coefficient 1 on both sides
                        key0 = min(set(la) | set(lb))
                        fa = pow(la[key0], -1, P) if la.get(key0) else 1
                        fb = pow(lb[key0], -1, P) if lb.get(key0) else 1
                        na = {w: v * fa % P for w, v in la.items()}
                        nb = {w: v * fb % P for w, v in lb.items()}
                        diff = [(w, na.get(w, 0), nb.get(w, 0)) for w in sorted(set(na) | set(nb)) if na.get(w, 0) != nb.get(w, 0)]
                        say('  ROWDIFF side %d (A,B,C): %d terms in copy, %d in deployed, %d differ after scaling the lowest wire to 1:' % (side_i, len(la), len(lb), len(diff)))
                        for w, x, y in diff[:12]:
                            say('     wire %s: copy coef %s, deployed coef %s' % (nmw(w, 2), x if x < P // 2 else x - P, y if y < P // 2 else y - P))
                for k in dx:
                    for c in [c for c in qa if cmp.cons_key(c) == k][:1]:
                        say('  NAMED copy-only row: ' + pr(c, 1))
                for k in dy:
                    for c in [c for c in qb if cmp.cons_key(c) == k][:1]:
                        say('  NAMED deployed-only row: ' + pr(c, 2))
            return 'different'
        say('quadratic rows: %d in each file, equal under the matching (exact check)' % len(qa))
        if os.environ.get('PP_DUMP_PAIRING') and not info_dumped:
            info_dumped.append(1)
            with open(os.environ['PP_DUMP_PAIRING'], 'w') as f_:
                f_.write('# accepted pairing, original wire ids: copy deployed scale(v_copy = scale * v_deployed)\n')
                for a_ in sorted(pi):
                    f_.write('%d %d %d\n' % (xa.src[a_], xb.src[pi[a_]], lam.get(a_, 1) if lam.get(a_, 1) < P // 2 else lam.get(a_, 1) - P))
            say('accepted pairing written to ' + os.environ['PP_DUMP_PAIRING'])
        return 'equivalent'


    if os.environ.get('PP_PAIRING'):
        # The pairing is PROPOSED by names, not searched. File PP_PAIRING: lines "copy_wire deployed_wire [scale]" in the ORIGINAL wire ids of
        # file 1 (the copy) and file 2 (the deployed file); scale = integer (v_copy = scale * v_deployed, e.g. -1 for an IsZero inverse), "auto" or absent = the
        # constant ratio of the value vectors if both are nonzero (else 1). Wires of one file that the names do not cover are paired with a wire of the other
        # file only if their value vectors are unique in both (the stage-1 pairs above). Exactly one finish() run, then the controls: crossing the partners of two
        # pairs of the same value class must be rejected. Every exact check is the same as in the search mode; nothing here is trusted.
        import time as _t
        t_p = _t.time()
        invA, invB = {}, {}
        for nw, o in xa.src.items():
            invA[o] = nw
        for nw, o in xb.src.items():
            invB[o] = nw
        pairs_f, lam_f, bad_val, merged, conflicts = {}, {}, 0, 0, 0
        zero_cls = defaultdict(list)
        taken_b = {}
        for ln in open(os.environ['PP_PAIRING']):
            f_ = ln.split()
            if len(f_) < 2 or f_[0].startswith('#'):
                continue
            ca_, cb_ = int(f_[0]), int(f_[1])
            sc_ = f_[2] if len(f_) > 2 else 'auto'
            ra_, rb_ = xa.alias.get(ca_), xb.alias.get(cb_)
            if ra_ is None or rb_ is None or ra_[0] != 'r' or rb_[0] != 'r':
                merged += 1
                continue
            a_, b_ = ra_[1], rb_[1]
            if (a_ in pairs_f and pairs_f[a_] != b_) or (b_ in taken_b and taken_b[b_] != a_):
                conflicts += 1
                continue
            pairs_f[a_] = b_
            taken_b[b_] = a_
            va_ = tuple(x[xa.src[a_]] for x in wa)
            vb_ = tuple(x[xb.src[b_]] for x in wb)
            cls_ = f_[3] if len(f_) > 3 else None
            if sc_ == 'inv':
                # IsZero/IsEqual inverse wire: the ratio of the values if they determine it, else the named factor -1
                if not any(va_) and not any(vb_):
                    sc_ = '-1'
                    zero_cls[cls_ or ''].append(a_)
                else:
                    sc_ = 'auto'
            if sc_ != 'auto':
                sc = int(sc_) % P
                if va_ != tuple(sc * y % P for y in vb_):
                    bad_val += 1
                lam_f[a_] = sc
            elif va_ == vb_:
                lam_f[a_] = 1
            else:
                nz = next((i for i, y in enumerate(vb_) if y), None)
                if nz is not None and va_[nz] and all(x == (va_[nz] * pow(vb_[nz], -1, P) % P) * y % P for x, y in zip(va_, vb_)):
                    lam_f[a_] = va_[nz] * pow(vb_[nz], -1, P) % P
                else:
                    bad_val += 1
        say('name pairing: %d pairs from the file, %d not in either reduced system (merged or constant), %d conflicting, %d whose values disagree' % (len(pairs_f), merged, conflicts, bad_val))
        fill = 0
        for a_, b_ in ([] if os.environ.get('PP_NOFILL') else pi.items()):
            if a_ not in pairs_f and b_ not in taken_b:
                pairs_f[a_] = b_
                taken_b[b_] = a_
                fill += 1
                if a_ in lam:
                    lam_f[a_] = lam[a_]
        say('name pairing: plus %d pairs unique by value that the names do not cover' % fill)
        pi = pairs_f
        lam.clear()
        lam.update({k: v for k, v in lam_f.items() if v != 1})
        quiet = lambda *a, **k: None
        say('name pairing: scale factors used on the copy side (v_copy = scale * v_deployed): %s' % dict(Counter((v if v < P // 2 else v - P) for v in lam.values())))
        verdict = finish(dict(pi), say)
        if verdict == 'different' and zero_cls and len(zero_cls) <= 5:
            # Inverse wires whose value is 0 in every witness (the input of the IsZero is 0 there) have no value-determined scale: -1 was the default
            # The sign convention of a gadget class can differ (IsZero written as (-in)*inv = out - 1 vs in*inv = 1 - out), so each CLASS
            # of such wires (deployed name with the indices removed) is tried with +1 and -1: at most 2^k exact checks, only the two named signs.
            import itertools
            keys = sorted(zero_cls)
            say('name pairing: zero-valued inverse wire classes with an undetermined sign: %s' % [(k, len(zero_cls[k])) for k in keys])
            base = dict(lam)
            for flips in itertools.product((False, True), repeat=len(keys)):
                if not any(flips):
                    continue
                lam.clear()
                lam.update(base)
                for k, fl in zip(keys, flips):
                    if fl:
                        for a_ in zero_cls[k]:
                            lam.pop(a_, None)   # scale +1
                v2 = finish(dict(pi), quiet)
                say('name pairing: sign +1 for classes %s: %s' % ([k for k, fl in zip(keys, flips) if fl], v2))
                if v2 == 'equivalent':
                    verdict = finish(dict(pi), say)
                    say('name pairing: scale factors now: %s' % dict(Counter((v if v < P // 2 else v - P) for v in lam.values())))
                    break
            else:
                lam.clear()
                lam.update(base)
        say('name pairing: exact check took %d s' % (_t.time() - t_p))
        if verdict == 'equivalent' and not os.environ.get('PP_NOCONTROL'):
            # control: cross the partners of two pairs of one value class (same value vector in every witness); the exact checks must reject at least one
            byv = defaultdict(list)
            for a_ in sorted(pi):
                byv[tuple(x[xa.src[a_]] for x in wa)].append(a_)
            groups = [g for g in byv.values() if len(g) > 1]
            groups.sort(key=len, reverse=True)
            ctl = []
            for g in groups[:int(os.environ.get('PP_CONTROLS', 6))]:
                cross = dict(pi)
                cross[g[0]], cross[g[1]] = cross[g[1]], cross[g[0]]
                ctl.append(finish(cross, quiet))
                if ctl[-1] == 'equivalent':
                    say('control note: crossing copy wires %d and %d (original ids; value class of %d wires) is ALSO equivalent: interchangeable wires' % (xa.src[g[0]], xa.src[g[1]], len(g)))
            sc_w = [a_ for a_ in sorted(pi) if lam.get(a_, 1) != 1]
            for k_ in range(min(3, len(sc_w) // 2)):
                cross = dict(pi)
                a1, a2 = sc_w[k_], sc_w[len(sc_w) - 1 - k_]
                cross[a1], cross[a2] = cross[a2], cross[a1]
                ctl.append(finish(cross, quiet))
            say('control: %d crossed-pair variants (same value class and scaled wires): %s' % (len(ctl), Counter(ctl)))
            if ctl and 'different' not in ctl:
                say('ERROR: the control was accepted every time; the exact checks do not see a crossed pair')
                return 'error'
            if not ctl:
                say('NOTE: no crossable pair found; control not run')
        return verdict
    info0 = {'want_sig': True}
    verdict = finish(dict(pi), say, info0)
    if verdict == 'different' and amb:
        # Tied wires (equal value vector in every witness: duplicated gadgets on one input, constants) are first paired in wire-id
        # order within each value class: a PROPOSAL only, the exact checks in finish() decide; duplicates of one gadget are
        # interchangeable as a whole, so a consistent order pairs them consistently.
        p_rank = dict(pi)
        # Pairing by the linear row that determines a tied wire from the matched wires (the same relation in both files, whatever
        # the form of their rows), repeated while it adds pairs: a PROPOSAL, the exact checks in finish() decide.
        inf_ = info0
        for _round in range(4):
            sa_, sb_ = defaultdict(list), defaultdict(list)
            for w, sg in inf_.get('sigA', {}).items():
                if w not in p_rank:
                    sa_[sg].append(w)
            taken = set(p_rank.values())
            for w, sg in inf_.get('sigB', {}).items():
                if w not in taken:
                    sb_[sg].append(w)
            added = 0
            for sg, xs in sa_.items():
                ys = sb_.get(sg, [])
                if len(xs) == len(ys):
                    for x, y in zip(sorted(xs), sorted(ys)):
                        p_rank[x] = y
                        added += 1
            say('tied wires paired by the linear row that determines them (round %d): %d' % (_round, added))
            if not added:
                break
            inf_ = {'want_sig': True}
            finish(dict(p_rank), lambda *a, **k: None, inf_)
        # First pass: neighbourhood fingerprints. A tied wire is described by the rows it occurs in: its role, and for every
        # already matched wire u in the same linear combination the pair (id of u in file 2, coefficient of u over coefficient of
        # the wire), plus the ids of matched wires in the other combinations of a quadratic row. A bit of a decomposition
        # x = sum 2^i b_i is thereby told apart by i and x. Wires with one fingerprint on each side are paired; the pairs enlarge
        # the matched set; repeat. Only a PROPOSAL: the exact checks in finish() decide.
        # Pairing by the quadratic rows a tied wire is in, written over the matched wires: the matched wires keep their (file 2)
        # number, a helper determined by the matched wires is replaced by its definition, the wire itself is the pivot of its side,
        # the sides are scaled so that the wire (resp. the first term) has coefficient 1. Wires with one such description in each
        # file are paired; repeated. A PROPOSAL like the others.
        def quad_occ(x):
            occ = defaultdict(list)
            for ri, c in enumerate(x.constraints):
                if any(w for w, _ in c[0]) and any(w for w, _ in c[1]):
                    for w in {w for lc in c for w, _ in lc if w >= nfix}:
                        occ[w].append(ri)
            return occ
        qoccA, qoccB = quad_occ(xa), quad_occ(xb)
        def desc(x, qocc, w, mapw, defs, lamx):
            out = []
            for ri in qocc[w]:
                sides = []
                for lc in x.constraints[ri]:
                    d, selfc = defaultdict(int), 0
                    for u, c in lc:
                        if u == w:
                            selfc = (selfc + c) % P
                        elif u < nfix:
                            d[u] = (d[u] + c) % P
                        elif mapw(u) is not None:
                            d[mapw(u)] = (d[mapw(u)] + c * lamx.get(u, 1)) % P
                        elif u in defs:
                            for k, v in defs[u]:
                                d[k] = (d[k] + c * v) % P
                    sides.append((selfc, {k: v for k, v in d.items() if v}))
                mine = [t for t, (sc, _) in enumerate(sides) if sc]
                if not mine:
                    continue
                t = mine[0]
                inv = pow(sides[t][0], -1, P)
                def norm(dd):
                    it = sorted(dd.items())
                    return tuple((k, v * pow(it[0][1], -1, P) % P) for k, v in it) if it else ()
                me = tuple(sorted((k, v * inv % P) for k, v in sides[t][1].items()))
                others = [norm(sides[u][1]) for u in range(3) if u != t]
                if t < 2:
                    out.append(('AB', me, others[0], others[1]))
                else:
                    out.append(('C', me, tuple(sorted(others))))
            return tuple(sorted(out))
        inf2_ = {'want_sig': True}
        finish(dict(p_rank), lambda *a, **k: None, inf2_)
        for _round in range(5):
            defA = {w: [(k[1] if k[0] == 'c' else 0, -v % P) for k, v in sg] for w, sg in inf2_.get('sigA', {}).items()}
            defB = {w: [(k[1] if k[0] == 'c' else 0, -v % P) for k, v in sg] for w, sg in inf2_.get('sigB', {}).items()}
            taken = set(p_rank.values())
            added = 0
            for v, la in va.items():
                lb = vb.get(v)
                if not lb:
                    continue
                ca_ = [w for w in la if w not in p_rank and qoccA.get(w)]
                cb_ = [w for w in lb if w not in taken and qoccB.get(w)]
                if not ca_ or not cb_:
                    continue
                fa_, fb_ = defaultdict(list), defaultdict(list)
                for w in ca_:
                    fa_[desc(xa, qoccA, w, p_rank.get, defA, lam)].append(w)
                for w in cb_:
                    fb_[desc(xb, qoccB, w, lambda u: u if u in taken else None, defB, {})].append(w)
                for f, xs in fa_.items():
                    ys = fb_.get(f, [])
                    if len(xs) == len(ys) and (len(xs) == 1 or os.environ.get('PP_DUP')):
                        # (PP_DUP: wires with the same description over the matched wires, equally many in each file, are paired in id order:
                        # duplicated gadgets on the same inputs are interchangeable as a whole; a proposal, the exact checks decide)
                        for x, y in zip(sorted(xs), sorted(ys)):
                            p_rank[x] = y
                            added += 1
            say('tied wires paired by their quadratic rows over the matched wires (round %d): %d' % (_round, added))
            if not added:
                break
            inf2_ = {'want_sig': True}
            finish(dict(p_rank), lambda *a, **k: None, inf2_)
        def occurrences(x):
            occ = defaultdict(list)
            for ri, c in enumerate(x.constraints):
                for t, lc in enumerate(c):
                    for w, co in lc:
                        if w >= nfix:
                            occ[w].append((ri, t))
            return occ
        occA, occB = occurrences(xa), occurrences(xb)
        def fingerprint(x, occ, w, ident):
            sig = []
            for ri, t in occ[w]:
                c = x.constraints[ri]
                quad = any(wi for wi, _ in c[0]) and any(wi for wi, _ in c[1])
                role = ('Q' if t < 2 else 'C') if quad else 'L'
                cw = next(co for wi, co in c[t] if wi == w)
                inv = pow(cw, -1, P)
                near = tuple(sorted((ident(u), co * inv % P) for u, co in c[t] if u != w and ident(u) is not None))
                far = tuple(sorted(ident(u) for t2, lc in enumerate(c) if t2 != t for u, _ in lc if ident(u) is not None)) if quad else ()
                sig.append((role, near, far))
            return tuple(sorted(sig))
        for _round in range(30):
            piB_ = set(p_rank.values())
            idA = lambda u: u if u < nfix else (p_rank[u] if u in p_rank else None)
            idB = lambda u: u if (u < nfix or u in piB_) else None
            new = 0
            for v, la in va.items():
                if v not in vb or len(la) < 1:
                    continue
                ca = [w for w in la if w not in p_rank]; cb = [w for w in vb[v] if w not in piB_]
                if not ca or not cb:
                    continue
                fa, fb = defaultdict(list), defaultdict(list)
                for w in ca: fa[fingerprint(xa, occA, w, idA)].append(w)
                for w in cb: fb[fingerprint(xb, occB, w, idB)].append(w)
                for f, xs in fa.items():
                    if len(xs) == 1 and len(fb.get(f, [])) == 1:
                        p_rank[xs[0]] = fb[f][0]; new += 1
            if not new:
                break
        say('tied wires: %d paired by neighbourhood fingerprints (proposal)' % (len(p_rank) - len(pi)))
        p_base = dict(p_rank)
        lam_base = dict(lam)
        wl_pair_state = type('S', (), {})()
        for attempt in (['plain'] + (['wl'] if os.environ.get('PP_WL') else [])):
            p_rank.clear()
            p_rank.update(p_base)
            lam.clear()
            lam.update(lam_base)
            if attempt == 'wl':
                # Colour refinement of the tied wires (always-equal value vectors) over ALL rows they occur in, with individualisation:
                # a wire is described by its rows, written over the matched wires (their file-2 number) and the current colours of the
                # unmatched tied wires; wires with one colour in each file are paired; when nothing is unique, the lowest wires of the
                # smallest shared colour class are paired and the refinement goes on. A PROPOSAL, the exact checks decide.
                import time
                t_wl = time.time()
                takenW = set(p_rank.values())
                tA = {w for v, la in va.items() if v in vb and len(la) > 1 for w in la if w not in p_rank}
                tB = {w for v, lb in vb.items() if v in va and len(lb) > 1 for w in lb if w not in takenW}
                rowsA, rowsB = defaultdict(list), defaultdict(list)
                for x_, rw in ((xa, rowsA), (xb, rowsB)):
                    for ri, c in enumerate(x_.constraints):
                        for w in {w for lc in c for w, _ in lc if w >= nfix}:
                            rw[w].append(ri)
                vclsA = {w: hash(('v', v)) for v, la in va.items() for w in la}
                vclsB = {w: hash(('v', v)) for v, lb in vb.items() for w in lb}
                colA = {w: vclsA[w] for w in tA}
                colB = {w: vclsB[w] for w in tB}
                def wl_desc(x, rows, w, ident, lamx):
                    out = []
                    for ri in rows[w]:
                        c = x.constraints[ri]
                        ns = []
                        for lc in c:
                            cw, items = 0, []
                            for u, co in lc:
                                if u == w:
                                    cw = (cw + co) % P
                                    continue
                                i_ = ident(u)
                                if i_ is not None:
                                    items.append((i_, co * lamx.get(u, 1) % P))
                            items.sort()
                            if cw:
                                sc, flag = pow(cw, -1, P), 1
                            elif items:
                                sc, flag = pow(items[0][1], -1, P), 0
                            else:
                                sc, flag = 1, 0
                            ns.append((flag, tuple((i_, co * sc % P) for i_, co in items)))
                        if any(u for u, _ in c[0]) and any(u for u, _ in c[1]):
                            out.append(('Q', tuple(sorted(ns[:2])), ns[2]))
                        else:
                            out.append(('L', ns[2]))
                    return hash(tuple(sorted(out, key=repr)))
                n_unique = n_indiv = 0
                for it_ in range(100000):
                    if time.time() - t_wl > float(os.environ.get('PP_WL_SECONDS', 1500)) or not colA or not colB:
                        break
                    movedA = {}
                    ident_a = lambda u: (0, u) if u < nfix else ((0, p_rank[u]) if u in p_rank else ((1, colA[u]) if u in colA else None))
                    ident_b = lambda u: (0, u) if (u < nfix or u in takenW) else ((1, colB[u]) if u in colB else None)
                    newA = {w: hash((colA[w], wl_desc(xa, rowsA, w, ident_a, lam))) for w in colA}
                    newB = {w: hash((colB[w], wl_desc(xb, rowsB, w, ident_b, {}))) for w in colB}
                    ga_, gb_ = defaultdict(list), defaultdict(list)
                    for w, c_ in newA.items():
                        ga_[c_].append(w)
                    for w, c_ in newB.items():
                        gb_[c_].append(w)
                    colA, colB = newA, newB
                    pairs_ = [(xs[0], gb_[c_][0]) for c_, xs in ga_.items() if len(xs) == 1 and len(gb_.get(c_, [])) == 1]
                    if pairs_:
                        for x_, y_ in pairs_:
                            p_rank[x_] = y_
                            takenW.add(y_)
                            del colA[x_]
                            del colB[y_]
                        n_unique += len(pairs_)
                        continue
                    # nothing unique: did the partition get finer (more classes than the last round)? then refine again, else individualise
                    ncls = len(ga_) + len(gb_)
                    if ncls > getattr(wl_pair_state, 'n', -1):
                        wl_pair_state.n = ncls
                        continue
                    shared = [(len(xs), min(xs), c_) for c_, xs in ga_.items() if len(gb_.get(c_, [])) == len(xs)]
                    if not shared:
                        break
                    _, _, c_ = min(shared)
                    x_, y_ = min(ga_[c_]), min(gb_[c_])
                    p_rank[x_] = y_
                    takenW.add(y_)
                    del colA[x_]
                    del colB[y_]
                    n_indiv += 1
                    wl_pair_state.n = -1
                say('colour refinement of tied wires: %d paired as unique, %d by individualisation, %d s; unpaired left %d / %d' % (n_unique, n_indiv, time.time() - t_wl, len(colA), len(colB)))
            for v, la in va.items():  # every value class present in both files, also those of different sizes (the surplus stays a helper)
                if v in vb and len(la) > 1:
                    for x, y in zip(sorted(w for w in la if w not in p_rank), sorted(w for w in vb[v] if w not in set(p_rank.values()))):
                        p_rank[x] = y
            # Undetermined helper wires that are free in every linear row (the `inv` wire of an IsZero/IsEqual gadget: one row
            # A * inv = C, nothing else) are paired through the wire A of their gadget, which is already paired. The row of such a wire,
            # written over the matched wires (helpers replaced by their definitions), is its description; A is scaled to leading
            # coefficient 1, C to leading coefficient 1; wires with the same description in both files, equally many, are paired
            # (a value check on the witnesses picks among identical descriptions); the wire of file 1 is lam times its partner, lam the ratio
            # of the leading coefficients of C (a constant multiple is allowed and named in the report). A PROPOSAL: the exact
            # checks in finish() decide.
            inv_pairs = []
            inv_key = {}
            infi = {'want_sig': True}
            finish(dict(p_rank), lambda *a, **k: None, infi)
            mA, mB = infi.get('missA', set()), infi.get('missB', set())
            if mA and mB:
                defA = {w: [(k[1] if k[0] == 'c' else 0, -v % P) for k, v in sg] for w, sg in infi.get('sigA', {}).items()}
                defB = {w: [(k[1] if k[0] == 'c' else 0, -v % P) for k, v in sg] for w, sg in infi.get('sigB', {}).items()}
                takenB = set(p_rank.values())
                def occ_all(x):
                    o = defaultdict(list)
                    for ri, c in enumerate(x.constraints):
                        for w in {w for lc in c for w, _ in lc if w >= nfix}:
                            o[w].append(ri)
                    return o
                oA, oB = occ_all(xa), occ_all(xb)
                def describe(x, occ, w, red):
                    if len(occ[w]) != 1:
                        return None
                    c = x.constraints[occ[w][0]]
                    if not (any(u for u, _ in c[0]) and any(u for u, _ in c[1])):
                        return None
                    for t in (0, 1):
                        if [u for u, _ in c[t]] == [w] and not any(u == w for u, _ in c[1 - t]) and not any(u == w for u, _ in c[2]):
                            sw, so, sc = c[t][0][1], red(c[1 - t]), red(c[2])
                            so = dict(so) if so is not None else None
                            sc = dict(sc) if sc is not None else None
                            if so is None or sc is None or not so or not sc:
                                return None
                            k0 = min(so)
                            a0 = so[k0]
                            it = sorted(so.items())
                            ia_ = pow(a0, -1, P)
                            sc_ = {k: v * pow(a0 * sw % P, -1, P) % P for k, v in sc.items()}
                            k1 = min(sc_)
                            l1 = sc_[k1]
                            i1 = pow(l1, -1, P)
                            return (tuple((k, v * ia_ % P) for k, v in it), tuple(sorted((k, v * i1 % P) for k, v in sc_.items()))), l1
                    return None
                # key: the reduced A side only (the C side holds `out` wires, which may themselves be tied and still mis-paired at this point);
                # inside a group the wire with the same C side is preferred, then the one whose witness values are lam times the other's.
                gA, gB = defaultdict(list), defaultdict(list)
                for w in mA:
                    r_ = describe(xa, oA, w, infi['redA'])
                    if r_:
                        gA[r_[0][0]].append((w, r_[0][1], r_[1]))
                for w in mB:
                    r_ = describe(xb, oB, w, infi['redB'])
                    if r_:
                        gB[r_[0][0]].append((w, r_[0][1], r_[1]))
                say('  descriptions: %d of %d in file 1, %d of %d in file 2; %d distinct A sides in file 1, %d in file 2, %d in common' % (sum(len(v) for v in gA.values()), len(mA), sum(len(v) for v in gB.values()), len(mB), len(gA), len(gB), len(set(gA) & set(gB))))
                for k, xs in gA.items():
                    ys = list(gB.get(k, []))
                    if len(xs) != len(ys):
                        say('  A side with %d wires in file 1 and %d in file 2 (first wires %s / %s): not paired' % (len(xs), len(ys), xs[0][0], ys[0][0] if ys else None))
                        continue
                    for x_, ck1, l1 in sorted(xs):
                        best = None
                        for y_, ck2, l2 in ys:
                            if ck1 == ck2:
                                best = (y_, ck2, l2)
                                break
                        if best is None:
                            for y_, ck2, l2 in ys:
                                lm = l1 * pow(l2, -1, P) % P
                                if all(wa[i][xa.src[x_]] == lm * wb[i][xb.src[y_]] % P for i in range(len(wa))):
                                    best = (y_, ck2, l2)
                                    break
                        if best is None:
                            best = ys[0]
                        ys.remove(best)
                        p_rank[x_] = best[0]
                        inv_pairs.append(x_)
                        inv_key[x_] = k
                        lam[x_] = l1 * pow(best[2], -1, P) % P
                say('IsZero-type wires free in the linear rows (undetermined: %d in file 1, %d in file 2): paired through the row that multiplies them: %d, of them %d with a constant factor other than 1' % (len(mA), len(mB), len(inv_pairs), sum(1 for x_ in inv_pairs if lam[x_] != 1)))
                for x_ in inv_pairs:
                    if lam[x_] != 1:
                        say('  scaled wire: file 1 reduced wire %d (original %d) = %s * file 2 reduced wire %d (original %d)' % (x_, xa.src[x_], lam[x_] if lam[x_] < P // 2 else lam[x_] - P, p_rank[x_], xb.src[p_rank[x_]]))
                        break
            if inv_pairs:
                r_inv = finish(dict(p_rank), say)
                pair_ = next(((a_, b_) for a_ in inv_pairs[:50] for b_ in inv_pairs[:50] if inv_key[a_] != inv_key[b_]), None)
                if r_inv == 'equivalent' and pair_:
                    # control: the same pairing with the partners of two such wires of different gadgets crossed must be rejected by the
                    # exact checks (the scale factors stay with the file 1 wires)
                    cross = dict(p_rank)
                    x1, x2 = pair_
                    cross[x1], cross[x2] = cross[x2], cross[x1]
                    rc = finish(cross, lambda *a, **k: None)
                    say('control: partners of the wires %d and %d (file 1, different gadgets) crossed: %s (must be different)' % (x1, x2, rc))
                    if rc == 'equivalent':
                        say('ERROR: the control was accepted; the exact checks do not see a crossed pair')
                        return 'error'
                if r_inv == 'equivalent':
                    say('tied wires paired by neighbourhood fingerprints and IsZero-type wires through their row; passed all the exact checks below')
                    return finish(p_rank, say)
            if finish(p_rank, say) == "equivalent":
                say('tied wires (value classes shared by both files) paired in wire-id order within each class; passed all the exact checks below')
                return finish(p_rank, say)
    if verdict == 'different' and amb:
        # Local search on the pairing of tied wires (a PROPOSAL; the exact checks in finish() decide): the wires in the rows that
        # differ are looked at, two of them of one value class swap their partners if that lowers the number of differing rows.
        import time
        quiet = lambda *a, **k: None
        t0 = time.time()
        cur = dict(p_rank)
        if os.environ.get('PP_RESUME'):
            import pickle
            cur, lam0 = pickle.load(open(os.environ['PP_RESUME'], 'rb'))
            lam.clear(); lam.update(lam0)
            for y in map(int, os.environ.get('PP_SCALE', '').split(',') if os.environ.get('PP_SCALE') else []):
                x_ = {b: a for a, b in cur.items()}[y]
                lam[x_] = (-lam.get(x_, 1)) % P
                say('named scaling: file 1 wire %d (partner of file 2 wire %d) is -1 times its partner' % (x_, y))
            if not os.environ.get('PP_CONTINUE'):
                r3 = finish(cur, say, {})
                say('resumed state with the named scaling: ' + r3)
                return r3
            say('resumed state of the pairing; the local search goes on from it')
        info = {}
        res_ = finish(cur, quiet, info)
        classB = {}
        for v, lb in vb.items():
            if len(lb) > 1:
                for y in lb:
                    classB[y] = v
        evals = 0
        while res_ != 'equivalent' and 'rank' in info and evals < int(os.environ.get('PP_EVALS', 200)) and time.time() - t0 < LOCAL_SEARCH_SECONDS:
            inv_ = {y: x for x, y in cur.items()}
            cand = sorted(w for w in info['wires'] if w in classB and w in inv_)
            score0 = info['rank']
            if os.environ.get('PP_STATE'):
                import pickle
                pickle.dump((dict(cur), dict(lam)), open(os.environ['PP_STATE'], 'wb'))
                if 'score' in info and info['score'] <= 4:
                    pickle.dump((dict(cur), dict(lam)), open(os.environ['PP_STATE'] + '.s%d' % info['score'], 'wb'))
            if os.environ.get('PP_SCALE') and info['rank'] > 0 and info['score'] <= int(os.environ.get('PP_SCALE_MAX', 2)):
                # named scaling: the file-1 partner of each listed file-2 wire is -1 times that wire
                trial_lam = dict(lam)
                for y in map(int, os.environ['PP_SCALE'].split(',')):
                    lam[inv_[y]] = (-lam.get(inv_[y], 1)) % P
                    say('named scaling: file 1 wire %d (partner of file 2 wire %d) is -1 times its partner' % (inv_[y], y))
                r3 = finish(cur, say, {})
                say('with the named scaling: ' + r3)
                return r3
            moved = False
            if os.environ.get('PP_PERMS2'):
                # JOINT permutations of the partners in the first PP_PERMS2 small classes that meet the differing rows (product of
                # their permutation groups), sharded PP_PERMS_SHARD=k/n; the exact checks in finish() decide.
                import itertools
                shard_k, shard_n = map(int, os.environ.get('PP_PERMS_SHARD', '0/1').split('/'))
                cls_ = []
                for v_ in sorted({classB[y] for y in cand}, key=str):
                    ys_ = sorted(y for y, v in classB.items() if v == v_ and y in inv_)
                    if len(ys_) == int(os.environ.get('PP_PERMS2_SIZE', 5)) and len(cls_) < int(os.environ['PP_PERMS2']):
                        cls_.append(ys_)
                say('  joint permutations of %d classes of sizes %s' % (len(cls_), [len(c) for c in cls_]))
                cnt_ = 0
                best_ = None
                for combo in itertools.product(*[list(itertools.permutations([inv_[y] for y in ys_])) for ys_ in cls_]):
                    cnt_ += 1
                    if cnt_ % shard_n != shard_k:
                        continue
                    trial = dict(cur)
                    for ys_, perm in zip(cls_, combo):
                        for y, x in zip(ys_, perm):
                            trial[x] = y
                    inf2 = {}
                    r2 = finish(trial, quiet, inf2)
                    evals += 1
                    if cnt_ % 20 == shard_k % 20 or r2 == 'equivalent':
                        say('    joint permutation %d: differing rows %s' % (cnt_, 0 if r2 == 'equivalent' else inf2.get('score')))
                    if r2 == 'equivalent':
                        cur, info, res_, moved = trial, inf2, r2, True
                        break
                break
            if os.environ.get('PP_PERMS') and 'perms_done' not in {}:
                # all permutations of the partners inside each small value class that meets the differing rows (PP_PERMS_SHARD=k/n splits them
                # over processes): single swaps may not lower the number of differing rows while a 3-cycle repairs the pairing
                import itertools
                shard_k, shard_n = map(int, os.environ.get('PP_PERMS_SHARD', '0/1').split('/'))
                cnt_ = 0
                for v_, mem_ in sorted({classB[y]: None for y in cand}.items(), key=lambda t: str(t[0])):
                    ys_ = sorted(y for y, v in classB.items() if v == v_ and y in inv_)
                    if not 2 <= len(ys_) <= 6:
                        continue
                    xs_ = [inv_[y] for y in ys_]
                    for perm in itertools.permutations(xs_):
                        cnt_ += 1
                        if cnt_ % shard_n != shard_k or list(perm) == xs_:
                            continue
                        trial = dict(cur)
                        for y, x in zip(ys_, perm):
                            trial[x] = y
                        inf2 = {}
                        r2 = finish(trial, quiet, inf2)
                        evals += 1
                        say('    class permutation (size %d): differing rows %s' % (len(ys_), 0 if r2 == 'equivalent' else inf2.get('score')))
                        if r2 == 'equivalent' or ('rank' in inf2 and inf2['rank'] > score0):
                            cur, info, res_, moved = trial, inf2, r2, True
                            break
                    if moved:
                        break
                if not moved:
                    break
                continue
            say('  local search: %d differing rows, %d candidate wires (classes of sizes %s)' % (info['score'], len(cand), sorted(Counter(classB[w] for w in cand).values())))
            members = defaultdict(list)
            for y, v in classB.items():
                if y in inv_:
                    members[v].append(y)
            swaps = [(y1, y2) for i1, y1 in enumerate(cand) for y2 in cand[i1 + 1:] if classB[y1] == classB[y2]]
            ncc = len(swaps)
            for y1 in cand:  # then the partners outside the differing rows, nearest ids first
                near = sorted((y2 for y2 in members[classB[y1]] if y2 not in info['wires']), key=lambda y2: abs(y2 - y1))[:12]
                swaps += [(y1, y2) for y2 in near]
            # moves that give the partner of a wire up to a wire of the same class that has none (a helper of that file): the classes
            # are of different sizes in the two files, which wire stays without a partner is part of the proposal too
            classA = {}
            for v, la in va.items():
                if len(la) > 1 and v in vb:
                    for x in la:
                        classA[x] = v
            freeB = defaultdict(list)
            for y, v in classB.items():
                if y not in inv_:
                    freeB[v].append(y)
            freeA = defaultdict(list)
            for x, v in classA.items():
                if x not in cur:
                    freeA[v].append(x)
            moves = [('flip', y1, 0) for y1 in sorted(info['wires']) if y1 in inv_ and info['rank'] > 0 and info['score'] <= 2] + [('drop', y1, 0) for y1 in cand] + [('swap', y1, y2) for y1, y2 in swaps[:ncc]] + [('shift', a, b) for y1, y2 in swaps[:ncc] for a, b in ((y1, y2), (y2, y1))] + [('swap', y1, y2) for y1, y2 in swaps[ncc:]]
            say('  classes of the candidates: size in file 2 %s, free in file 2 %s, free in file 1 %s' % ([len(vb[classB[y]]) for y in cand], [len(freeB[classB[y]]) for y in cand], [len(freeA[classA[inv_[y]]]) if inv_[y] in classA else -1 for y in cand]))
            for y1 in cand:
                x1 = inv_[y1]
                for y2 in sorted(freeB[classB[y1]], key=lambda y2: abs(y2 - y1))[:12]:
                    moves.append(('newB', y1, y2))
                if x1 in classA:
                    for x2 in sorted(freeA[classA[x1]], key=lambda x2: abs(x2 - x1))[:12]:
                        moves.append(('newA', y1, x2))
            for kind, y1, y2 in moves:
                trial = dict(cur)
                x1 = inv_[y1]
                lam_old = dict(lam)
                if kind == 'flip':  # the wire of file 1 is -1 times its partner (an inverse written with the other sign; a tied wire shows no sign)
                    lam[x1] = (-lam.get(x1, 1)) % P
                if kind == 'swap':
                    x2 = inv_[y2]
                    trial[x1], trial[x2] = y2, y1
                elif kind == 'drop':  # the pair is no pair: both wires stay helpers
                    del trial[x1]
                elif kind == 'shift':  # the partner of y2 takes the place of the partner of y1; y1 and the old partner of y2 are helpers
                    del trial[inv_[y2]]
                    trial[x1] = y2
                elif kind == 'newB':
                    trial[x1] = y2
                else:
                    del trial[x1]
                    trial[y2] = y1
                inf2 = {}
                r2 = finish(trial, quiet, inf2)
                evals += 1
                say('    %s: wires %d, %d: differing rows %s' % (kind, y1, y2, 0 if r2 == 'equivalent' else inf2.get('score')))
                if r2 == 'equivalent' or ('rank' in inf2 and inf2['rank'] > score0):
                    cur, info, res_, moved = trial, inf2, r2, True
                    break
                lam.clear()
                lam.update(lam_old)
                if evals >= int(os.environ.get('PP_EVALS', 200)) or time.time() - t0 > LOCAL_SEARCH_SECONDS:
                    break
            if not moved and evals < int(os.environ.get('PP_EVALS', 200)) and time.time() - t0 <= LOCAL_SEARCH_SECONDS:
                # no single swap helps: permutations of the partners of a few wires of one class (the wires in the differing rows
                # and their id neighbours: the wires of one gadget are allocated next to each other)
                import itertools
                bycls = defaultdict(set)
                for y in cand:
                    for d in range(-2, 3):
                        if classB.get(y + d) == classB[y] and (y + d) in inv_:
                            bycls[classB[y]].add(y + d)
                for v, st in bycls.items():
                    st = sorted(st)[:5]
                    for perm in itertools.permutations(st):
                        if list(perm) == st:
                            continue
                        trial = dict(cur)
                        for y, y2 in zip(st, perm):
                            trial[inv_[y]] = y2
                        inf2 = {}
                        r2 = finish(trial, quiet, inf2)
                        evals += 1
                        say('    permutation of the partners of wires %s of file 2 -> %s: differing rows %s' % (st, list(perm), 0 if r2 == 'equivalent' else inf2.get('score')))
                        if r2 == 'equivalent' or ('rank' in inf2 and inf2['rank'] > score0):
                            cur, info, res_, moved = trial, inf2, r2, True
                            break
                        if evals >= int(os.environ.get('PP_EVALS', 200)) or time.time() - t0 > LOCAL_SEARCH_SECONDS:
                            break
                    if moved:
                        break
            if not moved:
                break
        say('local search on the pairing of tied wires: %d evaluations, %d s; differing rows left: %s' % (evals, time.time() - t0, 0 if res_ == 'equivalent' else info.get('score')))
        if res_ != 'equivalent':
            finish(cur, say)
            inv2 = {y: x for x, y in cur.items()}
            for y in sorted(info.get('wires', ()))[:8]:
                if y in classB and y in inv2:
                    x = inv2[y]
                    say('  debug: file 2 wire %d (class size %d) is paired with file 1 wire %d' % (y, len(vb[classB[y]]), x))
                    for nm, xx, ww, ids in (('file 1', xa, x, lambda u: cur.get(u, 'a%d' % u) if u >= nfix else u), ('file 2', xb, y, lambda u: u)):
                        n_ = 0
                        for c in xx.constraints:
                            if any(u == ww for lc in c for u, _ in lc) and n_ < 3:
                                n_ += 1
                                say('    %s row: %s' % (nm, ' * '.join('(%s)' % ' + '.join('%s*%s' % (v if v < P // 2 else v - P, ids(u)) for u, v in lc[:6]) for lc in c)[:300]))
        if res_ == 'equivalent':
            say('tied wires paired by fingerprints, wire-id order and local search; passed all the exact checks below')
            # control: crossing the partners of two scaled (IsZero inverse) wires of different gadgets must be rejected by the exact checks
            scaled_ = [x for x in sorted(cur) if lam.get(x, 1) != 1]
            ctl_ = []
            for a_ in range(0, min(len(scaled_), 10)):
                b_ = len(scaled_) - 1 - a_
                if b_ <= a_:
                    break
                cross = dict(cur)
                cross[scaled_[a_]], cross[scaled_[b_]] = cross[scaled_[b_]], cross[scaled_[a_]]
                ctl_.append(finish(cross, quiet))
            say('control: partners of %d pairs of scaled wires crossed: %s (at least one must be different)' % (len(ctl_), ctl_))
            if ctl_ and 'different' not in ctl_:
                say('ERROR: the control was accepted every time; the exact checks do not see a crossed pair')
                return 'error'
            return finish(cur, say)
    if verdict == 'different' and amb:
        import itertools
        quiet = lambda *a, **k: None
        import math
        total = 1
        for a_, b_, v in amb:
            total *= math.factorial(len(b_))
            if total > 4096:
                break
        if total <= 4096:
            options = [list(itertools.permutations(b_)) for a_, b_, v in amb]
            tried = 0
            say('searching pairings of the tied wires; the reason the first one fails is shown:')
            for combo in itertools.product(*options):
                tried += 1
                p2 = dict(pi)
                for (a_, b_, v), perm in zip(amb, combo):
                    for x, y in zip(a_, perm):
                        p2[x] = y
                if finish(p2, say if tried == 1 else quiet) == 'equivalent':
                    say('wires tied by value (%d in %d classes) paired by search: pairing %d of %d passed all the exact checks below' % (n_amb, len(amb), tried, total))
                    return finish(p2, say)
            say('no pairing of the %d tied wire classes (%d combinations) passed the exact checks' % (len(amb), total))
        else:
            say('too many pairings to search (%d)' % total)
    return verdict


def main(argv):
    a = argv[1:]
    pos = []
    wa, wb = [], []
    cur = pos
    for x in a:
        if x == '--wit-a':
            cur = wa
        elif x == '--wit-b':
            cur = wb
        else:
            cur.append(x)
    if len(pos) != 2 or not wa or len(wa) != len(wb):
        print(__doc__)
        return 2
    ra, rb = cmp.read_r1cs(pos[0]), cmp.read_r1cs(pos[1])
    res = analyse(ra, rb, [read_wtns(x) for x in wa], [read_wtns(x) for x in wb])
    print('RESULT: ' + ('EQUIVALENT UP TO HELPER WIRES' if res == 'equivalent' else res.upper()))
    return {'equivalent': 0, 'different': 1}.get(res, 2)


if __name__ == '__main__':
    sys.exit(main(sys.argv))
