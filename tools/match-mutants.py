#!/usr/bin/env python3
"""Seeded bugs in a .r1cs, and for each a concrete accepted assignment whose
public inputs and outputs are wrong.

Mutants (applied to the compiled file, one at a time):
  drop      row i removed
  term      one non-constant term removed from one side of a linear row (a loosened relation)
For each mutant the tool tries to find a witness that satisfies every remaining row but has public
OUTPUTS different from the honest outputs for the same public INPUTS: it sets one wire of the changed row
to a value other than the honest one, recomputes all other wires from the inputs by solving rows that have
one unknown wire, and then checks every row of the mutant. "found" is proof (the mutant accepts that
assignment and the honest system does not: the honest outputs for those inputs are fixed by the honest
witness); "none found" is NOT a proof of redundancy (the solver is a heuristic: one perturbation per wire).

The honest outputs are those of the honest witness given (the witness generator of the system itself).
usage: match-mutants.py file.r1cs honest.wtns OUT.tsv [kinds=drop,term]
The first lines of OUT.tsv give the interface; each following line: kind, row, result, details.
"""
import importlib.util
import os
import random
import sys
from collections import defaultdict, deque

here = os.path.dirname(os.path.abspath(__file__))
sp = importlib.util.spec_from_file_location('sem', os.path.join(here, 'match-r1cs-semantic.py'))
sem = importlib.util.module_from_spec(sp)
sp.loader.exec_module(sem)
cmp, P = sem.cmp, sem.P


def merged(lc):
    m = {}
    for w, c in lc:
        m[w] = (m.get(w, 0) + c) % P
    return {w: c for w, c in m.items() if c}


class System:
    def __init__(self, r):
        self.r = r
        self.rows = [tuple(merged(lc) for lc in c) for c in r.constraints]
        self.by_wire = defaultdict(list)
        for i, row in enumerate(self.rows):
            for w in {w for lc in row for w in lc}:
                if w:
                    self.by_wire[w].append(i)


def ev(lc, val):
    return sum(c * val[w] for w, c in lc.items()) % P


def holds(row, val):
    a, b, c = row
    return ev(a, val) * ev(b, val) % P == ev(c, val)


def solve(rows, by_wire, nwires, known, active):
    """Propagate: rows (indices in `active`) with exactly one unknown wire determine it if it enters
    linearly. Returns the value list (None for unsolved)."""
    val = [None] * nwires
    val[0] = 1
    for w, v in known.items():
        val[w] = v
    unk = {}
    q = deque()
    for i in active:
        ws = {w for lc in rows[i] for w in lc if w and val[w] is None}
        unk[i] = len(ws)
        if len(ws) == 1:
            q.append(i)
    while q:
        i = q.popleft()
        if unk[i] != 1:
            continue
        a, b, c = rows[i]
        u = next(w for lc in rows[i] for w in lc if w and val[w] is None)
        def split(lc):
            k = lc.get(u, 0)
            rest = sum(x * val[w] for w, x in lc.items() if w != u) % P
            return k, rest
        (ca, a0), (cb, b0), (cc, c0) = split(a), split(b), split(c)
        if ca * cb % P:
            continue  # quadratic in u: not handled
        k = (ca * b0 + cb * a0 - cc) % P
        if not k:
            continue
        val[u] = (c0 - a0 * b0) * pow(k, -1, P) % P
        for j in by_wire[u]:
            if j in unk and any(u in lc for lc in rows[j]):
                unk[j] -= 1
                if unk[j] == 1:
                    q.append(j)
    return val


def try_mutant(sysm, mrows, active, cand_wires, honest, nfix, nout, rnd, plain=False):
    """mrows: the (possibly modified) rows list; active: row indices kept. Returns result tuple."""
    n = sysm.r.nWires
    ins = {w: honest[w] for w in range(nout + 1, nfix)}
    note = []
    if plain:
        # the mutant's own forward solution from the inputs (no wire perturbed)
        val = solve(mrows, sysm.by_wire, n, dict(ins), active)
        if any(v is None for v in val):
            note.append('forward: unsolved wires remain')
        elif [i for i in active if not holds(mrows[i], val)]:
            note.append('forward: some row violated (no assignment found)')
        else:
            outs = [val[o] for o in range(1, nout + 1)]
            if outs != [honest[o] for o in range(1, nout + 1)]:
                return ('FOUND', 'forward solution of the mutant from the honest inputs', outs, val)
            note.append('forward: outputs unchanged')
    for w in cand_wires:
        if nout < w < nfix:
            continue  # inputs are never perturbed; outputs may be (their defining row may be the mutated one)
        for delta in (rnd.randrange(2, P), 1):
            known = dict(ins)
            known[w] = (honest[w] + delta) % P
            val = solve(mrows, sysm.by_wire, n, known, active)
            if any(v is None for v in val):
                note.append('w%d: unsolved wires remain' % w)
                break
            bad = [i for i in active if not holds(mrows[i], val)]
            if bad:
                note.append('w%d: rows violated %d' % (w, len(bad)))
                break
            outs = [val[o] for o in range(1, nout + 1)]
            hon = [honest[o] for o in range(1, nout + 1)]
            if outs != hon:
                return ('FOUND', 'perturbed wire w%d; changed outputs %s' % (w, [o + 1 for o, (x, y) in enumerate(zip(outs, hon)) if x != y]), outs, val)
            note.append('w%d: satisfied, outputs unchanged' % w)
            break
    return ('none', '; '.join(note[:6]), None, None)


def main(argv):
    path, wpath, outp = argv[1:4]
    kinds = (argv[4] if len(argv) > 4 else 'drop,term').split(',')
    r = cmp.read_r1cs(path)
    honest = sem.read_wtns(wpath)
    assert sem.satisfies(r, honest) is None
    sysm = System(r)
    nfix, nout = r.nFixed, r.nPubOut
    rnd = random.Random(1)
    rows = sysm.rows
    allrows = list(range(len(rows)))
    stats = defaultdict(lambda: defaultdict(int))
    lines = []
    hon = [honest[o] for o in range(1, nout + 1)]
    for i in allrows:
        wires = sorted({w for lc in rows[i] for w in lc if w and not (nout < w < nfix)})
        if 'drop' in kinds:
            res, det, outs, val = try_mutant(sysm, rows, [j for j in allrows if j != i], wires, honest, nfix, nout, rnd)
            stats['drop'][res] += 1
            lines.append('drop\t%d\t%s\t%s%s' % (i, res, det, '\toutputs_mutant=%s' % outs if res == 'FOUND' else ''))
        a, b, c = rows[i]
        linear = not any(w for w in a) or not any(w for w in b)  # A or B is a constant: the row is a linear relation
        if 'term' in kinds and linear:
            for side in (0, 1, 2):
                for w in sorted(rows[i][side]):
                    if w == 0 or (nout < w < nfix) or len(rows[i][side]) < 2:
                        continue  # keep a side non-empty, never touch the constant term or an input's term
                    newrow = [dict(a), dict(b), dict(c)]
                    del newrow[side][w]
                    mrows = list(rows)
                    mrows[i] = tuple(newrow)
                    res, det, outs, val = try_mutant(sysm, mrows, allrows, [w] + [x for x in wires if x != w], honest, nfix, nout, rnd, plain=True)
                    stats['term'][res] += 1
                    lines.append('term\t%d\t%s\t%s\tterm of w%d removed from side %s%s' % (i, res, det, w, 'ABC'[side], '\toutputs_mutant=%s' % outs if res == 'FOUND' else ''))
    with open(outp, 'w') as f:
        f.write('# %s: %d rows, %d wires, outputs wires 1..%d, input wires %d..%d\n' % (path, len(rows), r.nWires, nout, nout + 1, nfix - 1))
        f.write('# inputs (wires %d..%d) = %s\n# honest outputs = %s\n' % (nout + 1, nfix - 1, [honest[w] for w in range(nout + 1, nfix)], hon))
        for k, v in stats.items():
            f.write('# %s: %s\n' % (k, dict(v)))
        f.write('\n'.join(lines) + '\n')
    for k, v in stats.items():
        print(k, dict(v))


if __name__ == '__main__':
    main(sys.argv)
