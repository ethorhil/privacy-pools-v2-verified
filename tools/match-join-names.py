#!/usr/bin/env python3
"""Join the copy's wire-origin export with the deployed .sym into a pairing PROPOSAL for match-r1cs-semantic.py (PP_PAIRING).

usage: match-join-names.py LEARN_ORIGINS.tsv LEARN_SYM LEARN_PAIRING  ORIGINS.tsv SYM  OUT_PAIRING  [REPORT]
 LEARN_*  : a size already settled by the exact check (1x1): the copy's origins TSV (PP/Export/Origins.lean), the deployed .sym, the accepted pairing (PP_DUMP_PAIRING).
 ORIGINS.tsv, SYM : the size to pair. Output: lines "copy_wire deployed_wire scale" for PP_PAIRING.
How: from the learning size a table (type, sub, pos) -> name relative to the deployed top-level prefix is built from the accepted pairs whose deployed
name starts with the copy's circomPrefix (pairs between interchangeable duplicates in other prefixes are not used); it must be a function (else exit 1).
A copy wire of the new size is then given the deployed name prefix + table(type, sub, pos); the deployed wire is the one carrying that name.
Nothing here is trusted: the exact check decides. Wires with no table entry or with a name not in the .sym are LISTED in the report, not guessed.
"""
import collections
import re
import sys


NOWIRE = set()   # deployed names that circom removed (wire number -1): no deployed wire


def read_sym(path):
    byname, byid = {}, collections.defaultdict(list)
    for l in open(path):
        f = l.rstrip().split(',', 3)
        if len(f) == 4 and int(f[1]) < 0:
            NOWIRE.add(f[3])
        if len(f) == 4 and int(f[1]) >= 0:
            byname[f[3]] = int(f[1])
            byid[int(f[1])].append(f[3])
    return byname, byid


def read_origins(path):
    rows = {}
    for l in open(path).read().split('\n')[1:]:
        f = l.split('\t')
        if len(f) in (8, 9):
            rows[int(f[0])] = dict(zip('signal kind leanVar top prefix type sub pos rel'.split(), f + ['-']))
    return rows


def main(a):
    lo, ls, lp, no, ns, out = a[:6]
    rep = open(a[6], 'w') if len(a) > 6 else sys.stdout
    lrows = read_origins(lo)
    _, lbyid = read_sym(ls)
    tab = collections.defaultdict(set)
    scales = collections.defaultdict(set)
    used = skipped = 0
    later = []
    for l in open(lp):
        if l[0] == '#':
            continue
        c, d, s = map(int, l.split())
        r = lrows.get(c)
        if r is not None and r['rel'] != '-':
            continue
        if r is None or r['kind'] in ('const', 'input', 'output'):
            continue
        ok = False
        for n in lbyid.get(d, []):
            if n.startswith(r['prefix']):
                tab[(r['type'], r['sub'], r['pos'])].add(n[len(r['prefix']):])
                ok = True
        used += ok
        skipped += not ok
        if not ok:
            later.append((r, lbyid.get(d, [])))
    # Pairs whose deployed partner is under another prefix (interchangeable duplicates: the same value range-checked twice): the copy's gadget is
    # given the relative name that the same (type, position) has under a sibling sub path and that the deployed name ends with. A proposal only.
    bytp = collections.defaultdict(set)
    for (t, sb, ps), v in list(tab.items()):
        bytp[(t, ps)] |= v
    for r, names in later:
        key = (r['type'], r['sub'], r['pos'])
        for n in names:
            c = [rel for rel in bytp.get((r['type'], r['pos']), ()) if n.endswith(rel)]
            if len(c) == 1:
                tab[key].add(c[0])
                break
        else:
            # flat gadget (Num2Bits and the like): the relative name is the last segment of the deployed name, e.g. '.out[17]'
            if r['type'].startswith('Num2Bits') and names and re.fullmatch(r'.*\.out\[\d+\]', names[0]):
                tab[key].add(re.sub(r'^.*(\.out\[\d+\])$', r'\1', names[0]))
    bad = {k: v for k, v in tab.items() if len(v) > 1}
    print('learning table: %d keys from %d pairs (%d pairs skipped: partner under another prefix), %d keys with more than one name' % (len(tab), used, skipped, len(bad)), file=rep)
    if bad:
        for k, v in list(bad.items())[:10]:
            print('  AMBIGUOUS', k, sorted(v), file=rep)
        return 1
    tab = {k: next(iter(v)) for k, v in tab.items()}
    lkeys = {(r['type'], r['sub'], r['pos']) for r in lrows.values() if r['kind'] not in ('const', 'input', 'output')}
    helper_keys = lkeys - set(tab)
    n_helper = 0
    n_explicit = n_aux = n_nowire = n_alias = 0
    rows = read_origins(no)
    byname, byid = read_sym(ns)
    pairs, miss_key, miss_name, taken = [], collections.Counter(), collections.Counter(), {}
    ex = {}
    for sg, r in sorted(rows.items()):
        if r['kind'] in ('const', 'input', 'output'):
            continue
        key = (r['type'], r['sub'], r['pos'])
        rel = tab.get(key)
        if r['rel'] != '-':
            rel = '.' + r['rel']   # the origin export's own table for the type (ValueConservation): name under the prefix, not learned
            n_explicit += 1
        elif rel is None and key in helper_keys:
            n_helper += 1   # unpaired in the learning size too: a helper wire of the copy (determined linearly), not paired by name
            continue
        if rel is None and r['pos'].startswith('a'):
            n_aux += 1   # CLean's product helper of an assert: not a circom signal; unnamed by construction, left unpaired (exact check decides)
            continue
        if rel is None:
            miss_key[(r['type'], r['prefix'].split('[')[0])] += 1
            ex.setdefault(('key', r['type'], r['prefix'].split('[')[0]), (sg, r['prefix'], key))
            continue
        nm = r['prefix'] + rel
        d = byname.get(nm)
        if d is None and nm in NOWIRE and nm.endswith('.isz.out'):
            # circom's IsEqual/IsZero: `.isz.out` is the wire of the gadget's `.out`; where that is also removed (one input: `matches` is the single
            # term), the wire is the `.in` of labelInherited[o]. Candidates in this order, the first one that has a wire; a proposal only.
            cands = [nm[:-len('.isz.out')] + '.out']
            m_ = re.fullmatch(r'(.*)\.labelMatches\[(\d+)\]\[0\]\.isz\.out', nm)
            if m_:
                cands.append('%s.labelInherited[%s].in' % (m_.group(1), m_.group(2)))
            for c_ in cands:
                if c_ in byname:
                    d = byname[c_]
                    n_alias += 1
                    break
        if d is None and nm in NOWIRE:
            n_nowire += 1   # the deployed name has no wire (removed by circom): the copy wire is a helper
            continue
        if d is None:
            miss_name[(r['type'], r['prefix'].split('[')[0])] += 1
            ex.setdefault(('name', r['type'], r['prefix'].split('[')[0]), (sg, nm, key))
            continue
        if d in taken:
            miss_name[('duplicate deployed wire', r['type'])] += 1
            continue
        taken[d] = sg
        pairs.append((sg, d, 'inv' if rel.endswith('.inv') else 'auto', re.sub(r'\[\d+\]', '[]', nm)))
    with open(out, 'w') as f:
        for sg, d, sc, cl in pairs:
            f.write('%d %d %s %s\n' % (sg, d, sc, cl))
    print('copy wires paired by name: %d' % len(pairs), file=rep)
    print('copy product helpers (aux, unnamed) left unpaired: %d; copy wires whose deployed name has no wire (circom removed it): %d' % (n_aux, n_nowire), file=rep)
    print('copy wires whose deployed name has no wire, paired through its .out / labelInherited alias: %d' % n_alias, file=rep)
    print('copy wires named by the explicit rel column (Circuit): %d' % n_explicit, file=rep)
    print('copy wires whose (type, sub, pos) was a helper (not paired) in the learning size: %d' % n_helper, file=rep)
    print('copy wires with no table entry for (type, sub, pos): %d' % sum(miss_key.values()), file=rep)
    for k, v in miss_key.most_common(40):
        print('   %6d %s   e.g. %s' % (v, k, ex[('key',) + k]), file=rep)
    print('copy wires whose derived name is not in the .sym (or is taken twice): %d' % sum(miss_name.values()), file=rep)
    for k, v in miss_name.most_common(40):
        print('   %6d %s   e.g. %s' % (v, k, ex.get(('name',) + k)), file=rep)
    return 0


if __name__ == '__main__':
    sys.exit(main(sys.argv[1:]))
