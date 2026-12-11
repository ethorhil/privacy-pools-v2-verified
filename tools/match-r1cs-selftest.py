#!/usr/bin/env python3
"""Self-test of match-r1cs-compare.py: it must say SAME for the changes it promises to ignore and
DIFFERENT for each real change. Uses a real .r1cs (for example the deployed deposit.r1cs).
usage: python3 -I match-r1cs-selftest.py <file.r1cs> [seed]
"""
import importlib.util
import os
import random
import sys
import time

here = os.path.dirname(os.path.abspath(__file__))
spec = importlib.util.spec_from_file_location('cmp', os.path.join(here, 'match-r1cs-compare.py'))
cmp = importlib.util.module_from_spec(spec)
spec.loader.exec_module(cmp)
P = cmp.P

path = sys.argv[1]
rnd = random.Random(int(sys.argv[2]) if len(sys.argv) > 2 else 1)
base = cmp.read_r1cs(path)
nfix = base.nFixed
fails = 0


def clone(r):
    n = cmp.R1CS()
    n.__dict__.update({k: v for k, v in r.__dict__.items() if k != 'constraints'})
    n.constraints = [tuple(list(lc) for lc in c) for c in r.constraints]
    return n


def check(name, r, want):
    global fails
    t = time.time()
    got, _ = cmp.compare(base, r, verbose=False)
    ok = got == want
    fails += not ok
    print('%-62s expected %-9s got %-9s %s (%.1fs)' % (name, want, got, 'ok' if ok else 'WRONG', time.time() - t))
    if got == 'different' and want == 'different':
        print('   --- what the tool prints for it:')
        import io, contextlib
        buf = io.StringIO()
        with contextlib.redirect_stdout(buf):
            cmp.compare(base, r, verbose=True)
        for line in buf.getvalue().splitlines():
            print('   | ' + line[:230])


def rand_scalar():
    return rnd.randrange(2, P - 1)


# ---- changes it must ignore
check('identical copy', clone(base), 'same')

# order of constraints and of terms in each linear combination
r = clone(base)
rnd.shuffle(r.constraints)
r.constraints = [tuple(rnd.sample(lc, len(lc)) for lc in c) for c in r.constraints]
check('constraints shuffled, terms shuffled', r, 'same')

# A and B swapped
r = clone(base)
r.constraints = [((c[1], c[0], c[2]) if rnd.random() < .5 else c) for c in r.constraints]
check('A and B swapped in half of the constraints', r, 'same')

# scaling: A by l, B by m, C by l*m
r = clone(base)
new = []
for a, b, c in r.constraints:
    l, m = rand_scalar(), rand_scalar()
    new.append(([(w, x * l % P) for w, x in a], [(w, x * m % P) for w, x in b], [(w, x * l * m % P) for w, x in c]))
r.constraints = new
check('every constraint scaled (A by l, B by m, C by lm)', r, 'same')

# internal wires renumbered
perm = list(range(nfix, base.nWires))
rnd.shuffle(perm)
pi = {nfix + i: perm[i] for i in range(len(perm))}
r = clone(base)
r.constraints = [tuple([(pi.get(w, w), x) for w, x in lc] for lc in c) for c in r.constraints]
newlab = [0] * r.nWires
for w in range(r.nWires):
    newlab[pi.get(w, w)] = base.wire2label[w]
r.wire2label = newlab
check('internal wires renumbered at random', r, 'same')

# all of it together
r2 = clone(r)
rnd.shuffle(r2.constraints)
new = []
for a, b, c in r2.constraints:
    l, m = rand_scalar(), rand_scalar()
    if rnd.random() < .5:
        a, b = b, a
    new.append((rnd.sample([(w, x * l % P) for w, x in a], len(a)), [(w, x * m % P) for w, x in b], [(w, x * l * m % P) for w, x in c]))
r2.constraints = new
check('all of the above together', r2, 'same')

# ---- changes it must report
def mutate(kind):
    r = clone(base)
    i = rnd.randrange(len(r.constraints))
    for _ in range(1000):
        i = rnd.randrange(len(r.constraints))
        if all(r.constraints[i]):  # all three sides non-empty
            break
    a, b, c = r.constraints[i]
    if kind == 'coef':
        lc = rnd.choice([x for x in (a, b, c) if len(x) >= 2] or [c])
        w, x = lc[0]
        lc[0] = (w, (x + 1) % P)
        return r, 'one coefficient changed by +1 (constraint #%d)' % i
    if kind == 'wire':
        lc = rnd.choice([x for x in (a, b, c) if x])
        k = rnd.randrange(len(lc))
        w, x = lc[k]
        cands = [v for v in range(nfix, r.nWires) if v != w and v not in [t for t, _ in lc]]
        lc[k] = (rnd.choice(cands), x)
        return r, 'one wire in one term replaced by another internal wire (constraint #%d)' % i
    if kind == 'drop':
        del r.constraints[i]
        return r, 'one constraint dropped (#%d)' % i
    if kind == 'dup':
        r.constraints.append(r.constraints[i])
        return r, 'one constraint duplicated (#%d)' % i
    if kind == 'term':
        a.append((rnd.randrange(nfix, r.nWires), 1))
        return r, 'one extra term in A (constraint #%d)' % i
    if kind == 'split':
        # same polynomial, different A/B/C split: move C into A as A + C? not equivalent in general;
        # use a genuine re-split: (A)(B)=C  ->  (A)(B) - C = 0 written as (A)(B)=C with B scaled
        # by two and A kept: that is allowed scaling, so instead make B -> B + B (the same terms
        # twice) which merges to 2B: allowed too. Real re-split below.
        pass
    if kind == 'fixed':
        a, b, c = r.constraints[i]
        lc = rnd.choice([x for x in (a, b, c) if x])
        k = rnd.randrange(len(lc))
        w, x = lc[k]
        lc[k] = (rnd.randrange(1, nfix) if w >= nfix else w, x) if w >= nfix else (w, (x * 2) % P)
        return r, 'one interface wire swapped in / coefficient doubled (constraint #%d)' % i


for kind in ['coef', 'wire', 'drop', 'dup', 'term']:
    for _ in range(2):
        m, desc = mutate(kind)
        check('MUTANT: ' + desc, m, 'different')

# the scaling freedom is exactly one factor per side: scaling only the C side is a change
r = clone(base)
j = next(k for k, c in enumerate(r.constraints) if c[2] and c[0] and c[1])
a, b, c = r.constraints[j]
r.constraints[j] = (a, b, [(w, x * 2 % P) for w, x in c])
check('MUTANT: only C of constraint #%d scaled by 2' % j, r, 'different')

# swapping the roles of two interface wires (outputs 1 and 2) in all constraints
if base.nPubOut >= 2:
    r = clone(base)
    sw = {1: 2, 2: 1}
    r.constraints = [tuple([(sw.get(w, w), x) for w, x in lc] for lc in c) for c in r.constraints]
    check('MUTANT: public outputs 1 and 2 exchanged (interface order)', r, 'different')

print('\nSELFTEST %s (%d wrong)' % ('OK' if not fails else 'FAILED', fails))
sys.exit(1 if fails else 0)
