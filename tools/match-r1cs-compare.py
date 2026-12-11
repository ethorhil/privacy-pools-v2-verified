#!/usr/bin/env python3
"""M4: decide whether two .r1cs files are the same constraint system.

Same means: there is a bijection between their wires that is the identity on the interface wires
(constant, public outputs, public inputs, private inputs: ids 0 .. nPubOut+nPubIn+nPrvIn) and a
bijection between their constraints, such that each constraint A*B=C of one maps to a constraint
A'*B'=C' of the other with
  - the internal wires renamed through the wire bijection,
  - A and B possibly swapped,
  - A scaled by a constant, B scaled by a constant, C scaled by the product of the two
    (so the whole constraint scaled by a constant, and the split of the scale between A and B free).
Order of constraints, order of terms inside a linear combination, and the numbering and naming of
internal wires do not matter. Nothing else is allowed: a different split of a constraint into
A, B, C, a merged or extra constraint, an extra wire in a constraint all count as a difference.

How it decides. Colour refinement (Weisfiler-Leman style) over the wire/constraint graph, using
only features that the allowed changes cannot alter, finds a candidate wire bijection; ties are
broken by individualisation. A "SAME" is printed only after the candidate bijection has been
checked exactly: every constraint of file 1, renamed, is brought to a canonical form and the two
multisets of canonical forms are equal. So the refinement can only fail to find a bijection
(it then says DIFFERENT or UNDECIDED), never wrongly certify one.

usage: match-r1cs-compare.py A.r1cs B.r1cs [--sym-a A.sym] [--sym-b B.sym] [--map-out FILE]
exit code: 0 same, 1 different, 2 undecided / error
Run it with `python3 -I` (no interpreter search path surprises).
"""
import hashlib
import struct
import sys
from collections import Counter, defaultdict
from itertools import product

P = 21888242871839275222246405745257275088548364400416034343698204186575808495617


# ---------------------------------------------------------------- r1cs file format

class R1CS:
    def __init__(self):
        self.n8 = 32
        self.prime = P
        self.nWires = self.nPubOut = self.nPubIn = self.nPrvIn = 0
        self.nLabels = 0
        self.constraints = []  # list of (A, B, C); each a list of (wire, coef)
        self.wire2label = []

    @property
    def nFixed(self):  # wire 0 (constant), outputs, public inputs, private inputs
        return 1 + self.nPubOut + self.nPubIn + self.nPrvIn

    def header(self):
        return dict(prime=self.prime, nWires=self.nWires, nPubOut=self.nPubOut, nPubIn=self.nPubIn,
                    nPrvIn=self.nPrvIn, nConstraints=len(self.constraints))


def read_r1cs(path):
    d = open(path, 'rb').read()
    if d[:4] != b'r1cs':
        raise ValueError('%s: not an r1cs file' % path)
    version, nsec = struct.unpack('<II', d[4:12])
    p = 12
    secs = {}
    for _ in range(nsec):
        t, l = struct.unpack('<IQ', d[p:p + 12])
        if t in secs:
            raise ValueError('%s: section %d twice' % (path, t))
        secs[t] = (p + 12, l)
        p += 12 + l
    extra = sorted(set(secs) - {1, 2, 3})
    if extra:
        raise ValueError('%s: sections %s (custom gates?) not handled' % (path, extra))
    r = R1CS()
    o, _ = secs[1]
    r.n8 = struct.unpack('<I', d[o:o + 4])[0]
    r.prime = int.from_bytes(d[o + 4:o + 4 + r.n8], 'little')
    o += 4 + r.n8
    r.nWires, r.nPubOut, r.nPubIn, r.nPrvIn = struct.unpack('<IIII', d[o:o + 16])
    r.nLabels, nCons = struct.unpack('<QI', d[o + 16:o + 28])
    o, l = secs[2]
    end = o + l
    n8 = r.n8
    for _ in range(nCons):
        lcs = []
        for _ in range(3):
            n = struct.unpack('<I', d[o:o + 4])[0]
            o += 4
            lc = []
            for _ in range(n):
                w = struct.unpack('<I', d[o:o + 4])[0]
                c = int.from_bytes(d[o + 4:o + 4 + n8], 'little')
                lc.append((w, c))
                o += 4 + n8
            lcs.append(lc)
        r.constraints.append(tuple(lcs))
    if o != end:
        raise ValueError('%s: constraint section length mismatch' % path)
    o, l = secs[3]
    r.wire2label = list(struct.unpack('<%dQ' % r.nWires, d[o:o + 8 * r.nWires]))
    return r


def write_r1cs(r, path):
    n8 = r.n8
    s1 = struct.pack('<I', n8) + r.prime.to_bytes(n8, 'little') + struct.pack(
        '<IIIIQI', r.nWires, r.nPubOut, r.nPubIn, r.nPrvIn, r.nLabels, len(r.constraints))
    b = bytearray()
    for cons in r.constraints:
        for lc in cons:
            b += struct.pack('<I', len(lc))
            for w, c in lc:
                b += struct.pack('<I', w) + c.to_bytes(n8, 'little')
    s3 = struct.pack('<%dQ' % r.nWires, *r.wire2label)
    out = b'r1cs' + struct.pack('<II', 1, 3)
    for t, s in ((1, s1), (2, bytes(b)), (3, s3)):
        out += struct.pack('<IQ', t, len(s)) + s
    open(path, 'wb').write(out)


def read_sym(path):
    """wire id -> a name (the shortest one if a wire has several)."""
    names = {}
    for line in open(path):
        parts = line.rstrip('\n').split(',', 3)
        if len(parts) == 4:
            w = int(parts[1])
            if w >= 0 and (w not in names or len(parts[3]) < len(names[w])):
                names[w] = parts[3]
    return names


# ---------------------------------------------------------------- exact check

def lc_canon(lc):
    """(normaliser, tuple of (wire, coef/normaliser)) with the normaliser the coefficient of the
    lowest wire id. Terms of equal wires are merged; zero terms dropped."""
    m = {}
    for w, c in lc:
        m[w] = (m.get(w, 0) + c) % P
    items = sorted((w, c) for w, c in m.items() if c)
    if not items:
        return 1, ()
    n = items[0][1]
    ninv = pow(n, -1, P)
    return n, tuple((w, c * ninv % P) for w, c in items)


def cons_key(cons, pi=None):
    """Canonical form of a constraint under the allowed changes, after renaming wires with pi."""
    lcs = []
    for lc in cons:
        if pi is not None:
            lc = [(pi.get(w, w), c) for w, c in lc]
        lcs.append(lc_canon(lc))
    (na, A), (nb, B), (nc, C) = lcs
    if not C:
        kappa = 0
    elif not A or not B:
        kappa = -1  # A*B is zero whatever the other side is; keep the shape, drop the scale
    else:
        kappa = nc * pow(na * nb % P, -1, P) % P
    if not A or not B:
        # (A,B,C) with one empty side says C = 0; the other side is dead weight but kept as shape
        pair = (A, B) if A <= B else (B, A)
    else:
        pair = (A, B) if A <= B else (B, A)
    return (pair, C, kappa)


def exact_check(x, y, pi):
    """True iff the constraints of x, with wires renamed by pi, equal those of y as multisets of
    canonical forms. Returns (ok, kx_only, ky_only) with a few leftover examples."""
    cx = Counter()
    where = {}
    for i, c in enumerate(x.constraints):
        k = cons_key(c, pi)
        cx[k] += 1
        where.setdefault(k, i)
    cy = Counter()
    wherey = {}
    for i, c in enumerate(y.constraints):
        k = cons_key(c)
        cy[k] += 1
        wherey.setdefault(k, i)
    dx = cx - cy
    dy = cy - cx
    return (not dx and not dy), [where[k] for k in dx][:5], [wherey[k] for k in dy][:5]


# ---------------------------------------------------------------- refinement features

def lc_features(lc):
    """Name-free description of a linear combination under scaling by a constant.
    Returns (terms, tiebreak) where terms = [(wire, coefset)], coefset = sorted tuple of the
    normalised coefficients the wire gets over all optimal normalisers, and normalisers = the
    normalisers that achieve the lexicographically least multiset."""
    m = {}
    for w, c in lc:
        m[w] = (m.get(w, 0) + c) % P
    items = [(w, c) for w, c in m.items() if c]
    if not items:
        return [], (), (1,)
    vals = sorted(set(c for _, c in items))
    best = None
    ties = []
    for cand in vals:
        inv = pow(cand, -1, P)
        ms = tuple(sorted(c * inv % P for _, c in items))
        if best is None or ms < best:
            best, ties = ms, [cand]
        elif ms == best:
            ties.append(cand)
    invs = [pow(t, -1, P) for t in ties]
    terms = [(w, tuple(sorted(set(c * iv % P for iv in invs)))) for w, c in items]
    return terms, best, tuple(ties)


def dig(obj):
    """60-bit digest of a tuple of big ints. Python's hash() of an int is taken modulo 2^61-1, so
    2^k and 2^(k+61) would collide; coefficients are powers of two here, hence this."""
    return int.from_bytes(hashlib.blake2b(repr(obj).encode(), digest_size=8).digest(), 'little') & ((1 << 60) - 1)


class Side:
    """A file prepared for refinement."""

    def __init__(self, r, init=None):
        self.r = r
        n = len(r.constraints)
        self.lcs = []      # per constraint: three lists of (wire, coefset)
        self.shape = []    # per constraint: static scale-free data
        for cons in r.constraints:
            f = [lc_features(lc) for lc in cons]
            (ta, ma, na), (tb, mb, nb), (tc, mc, nc) = f
            if not mc:
                kap = (0,)
            elif not ma or not mb:
                kap = (-1,)
            else:
                kap = tuple(sorted(set(c * pow(a * b % P, -1, P) % P for a in na for b in nb for c in nc)))
            ta, tb, tc = ([(w, dig(cs)) for w, cs in t] for t in (ta, tb, tc))
            kap = dig(kap)
            self.lcs.append((ta, tb, tc))
            self.shape.append((kap, tuple(sorted((len(ta), len(tb)))), len(tc)))
        self.inc = defaultdict(list)  # wire -> [(constraint, side 0=A/B 1=C, coefset)]
        for i, (ta, tb, tc) in enumerate(self.lcs):
            for w, cs in ta:
                self.inc[w].append((i, 0, cs))
            for w, cs in tb:
                self.inc[w].append((i, 0, cs))
            for w, cs in tc:
                self.inc[w].append((i, 1, cs))
        self.wcol = [0] * r.nWires
        for w in range(r.nFixed):
            self.wcol[w] = hash(('fixed', w))
        if init:  # seed colours for internal wires (e.g. from matched values)
            for w, c in init.items():
                self.wcol[w] = c
        self.ccol = [0] * n
        self.refresh_cons()

    def refresh_cons(self):
        wc = self.wcol
        out = []
        for (ta, tb, tc), sh in zip(self.lcs, self.shape):
            sa = hash(tuple(sorted((wc[w], cs) for w, cs in ta)))
            sb = hash(tuple(sorted((wc[w], cs) for w, cs in tb)))
            sc = hash(tuple(sorted((wc[w], cs) for w, cs in tc)))
            out.append(hash((tuple(sorted((sa, sb))), sc, sh)))
        self.ccol = out

    def step(self):
        """one refinement round: wires from constraints, then constraints from wires."""
        cc = self.ccol
        new = list(self.wcol)
        for w in range(self.r.nFixed, self.r.nWires):
            rec = self.inc.get(w)
            new[w] = hash((self.wcol[w], tuple(sorted((cc[i], s, cs) for i, s, cs in rec))) if rec else (self.wcol[w], ()))
        self.wcol = new
        self.refresh_cons()

    def individualise(self, w, tag):
        self.wcol[w] = hash(('ind', tag))
        self.refresh_cons()

    def nclasses(self):
        return len(set(self.wcol[self.r.nFixed:]))


def hist(cols):
    return Counter(cols)


def refine_pair(a, b, maxr=60):
    """Refine both sides in lockstep. Returns (status, round, detail) where status is 'equal'
    (histograms of wire and constraint colours agree at the stable partition) or 'differ'."""
    if hist(a.ccol) != hist(b.ccol):
        return 'differ', 0
    for rnd in range(1, maxr + 1):
        ka, kb = a.nclasses(), b.nclasses()
        a.step()
        b.step()
        if hist(a.ccol) != hist(b.ccol) or hist(a.wcol[a.r.nFixed:]) != hist(b.wcol[b.r.nFixed:]):
            return 'differ', rnd
        if a.nclasses() == ka and b.nclasses() == kb:
            return 'equal', rnd
    return 'equal', maxr


# ---------------------------------------------------------------- reporting

def show_lc(lc, names):
    if not lc:
        return '0'
    def nm(w):
        if w == 0:
            return '1'
        return names.get(w, 'w%d' % w) if names else 'w%d' % w
    def co(c):
        return str(c if c < P // 2 else c - P)
    return ' + '.join(('%s*%s' % (co(c), nm(w)) if w else co(c)) for w, c in lc)


def show_cons(i, r, names):
    a, b, c = r.constraints[i]
    return 'constraint #%d: (%s) * (%s) = (%s)' % (i, show_lc(a, names), show_lc(b, names), show_lc(c, names))


def first_difference(a, b, rnd, names_a, names_b, n=3):
    """Constraints in colour classes whose sizes differ between the two files, at the earliest
    refinement round that tells them apart."""
    ca, cb = Counter(a.ccol), Counter(b.ccol)
    print('FIRST DIFFERENCE (found at refinement round %d: the neighbourhoods of radius %d around these constraints differ):' % (rnd, rnd))
    cls_a = [c for c in ca if ca[c] > cb.get(c, 0)]
    cls_b = [c for c in cb if cb[c] > ca.get(c, 0)]
    print('  %d class(es) of file 1 and %d of file 2 have no equal-sized counterpart in the other file' % (len(cls_a), len(cls_b)))
    for c in cls_a[:n]:
        print('  file 1: class of %d constraint(s), file 2 has %d of this class; lowest-numbered member:' % (ca[c], cb.get(c, 0)))
        print('    ' + show_cons(a.ccol.index(c), a.r, names_a))
    for c in cls_b[:n]:
        print('  file 2: class of %d constraint(s), file 1 has %d of this class; lowest-numbered member:' % (cb[c], ca.get(c, 0)))
        print('    ' + show_cons(b.ccol.index(c), b.r, names_b))
    if rnd == 0:
        print('  (round 0: the constraint itself differs in shape, scale-free coefficients or term count)')


def compare(ra, rb, names_a=None, names_b=None, verbose=True, map_out=None, ignore_sizes=False):
    """returns ('same'|'different'|'undecided', pi or None)"""
    say = print if verbose else (lambda *a, **k: None)
    ha, hb = ra.header(), rb.header()
    if ignore_sizes:
        # diagnostic mode: sizes may differ; the result can then never be SAME
        for k in ('nWires', 'nConstraints'):
            ha.pop(k), hb.pop(k)
    if ha != hb:
        say('FIRST DIFFERENCE: headers differ')
        for k in ha:
            if ha[k] != hb[k]:
                say('  %s: file 1 = %s, file 2 = %s' % (k, ha[k], hb[k]))
        return 'different', None
    say('headers equal: %s' % ha)
    a, b = Side(ra), Side(rb)
    st, rnd = refine_pair(a, b)
    if ignore_sizes and st == 'equal':
        return 'undecided', None
    if st == 'differ':
        if verbose:
            # re-run to the round before the split to show the classes at the splitting round
            first_difference(a, b, rnd, names_a, names_b)
        return 'different', None
    say('refinement stable after %d rounds: %d internal wire classes in each file' % (rnd, a.nclasses()))
    # Build the bijection. Wires in a class of more than one member are tied by the refinement.
    # Strategy 1 (fast): pair the members of every tied class in order at once, refine, check
    # exactly. Strategy 2 (slow): break ties one pair at a time, refining after each.
    nfix = ra.nFixed

    def classes(a_, b_):
        ca = defaultdict(list)
        cb = defaultdict(list)
        for w in range(nfix, ra.nWires):
            ca[a_.wcol[w]].append(w)
            cb[b_.wcol[w]].append(w)
        return ca, cb

    def pairing(a_, b_):
        ca, cb = classes(a_, b_)
        pi_ = {}
        for c, xs in ca.items():
            ys = cb[c]
            if len(xs) != len(ys):
                return None
            for x, y in zip(xs, ys):
                pi_[x] = y
        return pi_

    ca, cb = classes(a, b)
    tied = [c for c in ca if len(ca[c]) > 1 and a.inc.get(ca[c][0])]
    nties = sum(len(ca[c]) for c in tied)
    say('%d internal wires sit in %d tied classes' % (nties, len(tied)))
    mode = 'batch'
    if tied:
        sa_col, sb_col = list(a.wcol), list(b.wcol)
        tag = 0
        for c in tied:
            for x, y in zip(ca[c], cb[c]):
                tag += 1
                a.wcol[x] = hash(('ind', tag))
                b.wcol[y] = hash(('ind', tag))
        a.refresh_cons()
        b.refresh_cons()
        st, _ = refine_pair(a, b)
        pi = pairing(a, b) if st == 'equal' else None
        ok, ex, ey = exact_check(ra, rb, pi) if pi else (False, [], [])
        if not ok:
            say('batch pairing of tied classes failed the exact check; breaking ties one pair at a time')
            mode = 'sequential'
            a, b = Side(ra), Side(rb)
            refine_pair(a, b)
            tag = 0
            for _ in range(100000):
                ca, cb = classes(a, b)
                multi = [c for c in ca if len(ca[c]) > 1 and a.inc.get(ca[c][0])]
                if not multi:
                    break
                c = min(multi, key=lambda c: (len(ca[c]), c))
                xw = ca[c][0]
                done = False
                for yw in cb[c][:8]:
                    tag += 1
                    sa_col, sb_col = list(a.wcol), list(b.wcol)
                    a.individualise(xw, tag)
                    b.individualise(yw, tag)
                    st, _ = refine_pair(a, b)
                    if st == 'equal':
                        done = True
                        break
                    a.wcol, b.wcol = sa_col, sb_col
                    a.refresh_cons()
                    b.refresh_cons()
                if not done:
                    say('UNDECIDED: could not break a symmetry of %d wires consistently (refinement is incomplete, not a proof of difference)' % len(ca[c]))
                    return 'undecided', None
            pi = pairing(a, b)
    else:
        pi = pairing(a, b)
    if pi is None:
        say('UNDECIDED: internal inconsistency in class sizes')
        return 'undecided', None
    ok, ex, ey = exact_check(ra, rb, pi)
    if ok:
        say('SAME: wire bijection with %d internal wires (ties broken: %s) checked exactly; the %d constraints of file 1, renamed, equal those of file 2 as a multiset of canonical forms' % (len(pi), mode if tied else 'none needed', len(ra.constraints)))
        if map_out:
            with open(map_out, 'w') as f:
                for x in sorted(pi):
                    f.write('%d %d\n' % (x, pi[x]))
            say('wire map (file 1 -> file 2, internal wires) written to %s' % map_out)
        return 'same', pi
    say('UNDECIDED: refinement found a candidate bijection but the exact check failed (%d / %d constraints left over)' % (len(ex), len(ey)))
    for i in ex[:3]:
        say('  file 1  ' + show_cons(i, ra, names_a))
    for i in ey[:3]:
        say('  file 2  ' + show_cons(i, rb, names_b))
    return 'undecided', None


def main(argv):
    args = [x for x in argv[1:] if not x.startswith('--')]
    opts = {}
    it = iter(argv[1:])
    for x in it:
        if x.startswith('--'):
            opts[x] = next(it)
    pos = [x for x in argv[1:] if not x.startswith('--') and x not in opts.values()]
    if len(pos) != 2:
        print(__doc__)
        return 2
    ra, rb = read_r1cs(pos[0]), read_r1cs(pos[1])
    na = read_sym(opts['--sym-a']) if '--sym-a' in opts else None
    nb = read_sym(opts['--sym-b']) if '--sym-b' in opts else None
    print('file 1: %s\nfile 2: %s' % (pos[0], pos[1]))
    res, _ = compare(ra, rb, na, nb, True, opts.get('--map-out'))
    print('RESULT: ' + res.upper())
    return {'same': 0, 'different': 1, 'undecided': 2}[res]


if __name__ == '__main__':
    sys.exit(main(sys.argv))
