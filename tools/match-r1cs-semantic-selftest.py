#!/usr/bin/env python3
"""Self-test of match-r1cs-semantic.py on a real system and real witnesses.
usage: match-r1cs-semantic-selftest.py file.r1cs seed w1.wtns [w2.wtns ...]   (use many witnesses on big systems)
Each variant B of the system is paired with matching witnesses; expected verdict in the table."""
import importlib.util, os, random, sys, io, contextlib
here = os.path.dirname(os.path.abspath(__file__))
sp = importlib.util.spec_from_file_location('sem', os.path.join(here, 'match-r1cs-semantic.py'))
sem = importlib.util.module_from_spec(sp); sp.loader.exec_module(sem)
cmp, P = sem.cmp, sem.P
base = cmp.read_r1cs(sys.argv[1])
rnd = random.Random(int(sys.argv[2]))
wits = [sem.read_wtns(x) for x in sys.argv[3:]]
nfix = base.nFixed
fails = 0

def clone(r):
    n = cmp.R1CS(); n.__dict__.update({k: v for k, v in r.__dict__.items() if k != 'constraints'})
    n.constraints = [tuple(list(lc) for lc in c) for c in r.constraints]
    return n

def is_lin(c):
    return not any(w for w, _ in c[0]) and not any(w for w, _ in c[1])

def linear_rows(r):
    return [i for i, c in enumerate(r.constraints) if is_lin(c) and len(c[2]) >= 2]

ONLY = os.environ.get('SELFTEST_ONLY')  # run only the cases whose name contains this text

def check(name, r, ws, want, wa=None):
    global fails
    if ONLY and ONLY not in name:
        return
    buf = io.StringIO()
    with contextlib.redirect_stdout(buf):
        got = sem.analyse(base, r, wa or wits, ws, verbose=True)
    ok = got == want
    fails += not ok
    print('%-70s expected %-10s got %-10s %s' % (name, want, got, 'ok' if ok else 'WRONG'))
    if want != 'equivalent':
        for line in buf.getvalue().splitlines():
            if line.startswith(('FIRST', 'ERROR', '  ')):
                print('     | ' + line[:200])
                break

check('identical', clone(base), wits, 'equivalent')

# renumber internal wires, shuffle rows, scale sides
perm = list(range(nfix, base.nWires)); rnd.shuffle(perm)
pi = {nfix + i: perm[i] for i in range(len(perm))}
r = clone(base)
new = []
for a, b, c in r.constraints:
    l, m = rnd.randrange(2, P), rnd.randrange(2, P)
    f = lambda lc, s: rnd.sample([(pi.get(w, w), x * s % P) for w, x in lc], len(lc))
    new.append((f(a, l), f(b, m), f(c, l * m)))
rnd.shuffle(new); r.constraints = new
ws = []
for w in wits:
    v = [0] * len(w)
    for i, x in enumerate(w): v[pi.get(i, i)] = x
    ws.append(v)
check('wires renumbered, rows shuffled, sides rescaled', r, ws, 'equivalent')

# a linear row replaced by its sum with another linear row (same row space)
r = clone(base); lr = linear_rows(r); i, j = lr[3], lr[40]
a, b, c = r.constraints[i]; a2, b2, c2 = r.constraints[j]
m = {}
for w, x in c + c2: m[w] = (m.get(w, 0) + x) % P
r.constraints[i] = ([], [], [(w, x) for w, x in m.items() if x])
check('one linear row replaced by its sum with another linear row', r, wits, 'equivalent')

# a determined helper wire: new wire h = x + 5 with its defining row, nothing else uses it
r = clone(base); h = r.nWires; r.nWires += 1; r.nLabels += 1; r.wire2label = r.wire2label + [h]
x = nfix + 10
r.constraints.append(([], [], [(h, 1), (x, P - 1), (0, P - 5)]))
check('added helper wire h = x + 5 with its defining row', r, [w + [(w[x] + 5) % P] for w in wits], 'equivalent')

# a quadratic row A*B = C split into A*B = z and z = C with a new wire z (the copy's form)
r = clone(base); h = r.nWires; r.nWires += 1; r.nLabels += 1; r.wire2label = r.wire2label + [h]
qi = next(i for i, c in enumerate(r.constraints) if not is_lin(c) and len(c[2]) >= 1)
a, b, c = r.constraints[qi]
def evlc(lc, w): return sum(x * w[i] for i, x in lc) % P
r.constraints[qi] = (a, b, [(h, 1)])
r.constraints.append(([], [], [(h, 1)] + [(w, (P - x) % P) for w, x in c]))
check('quadratic row split into product wire plus linear row', r, [w + [evlc(c, w)] for w in wits], 'equivalent')

# an undetermined helper wire, boolean-constrained, value 0 in the witnesses
r = clone(base); h = r.nWires; r.nWires += 1; r.nLabels += 1; r.wire2label = r.wire2label + [h]
r.constraints.append(([(h, 1)], [(h, 1)], [(h, 1)]))
check('MUTANT: extra wire h with h*h = h only (undetermined)', r, [w + [0] for w in wits], 'different')

# one linear row dropped; one quadratic row dropped
r = clone(base); del r.constraints[linear_rows(r)[5]]
check('MUTANT: one linear row dropped', r, wits, 'different')
r = clone(base); qi = next(i for i, c in enumerate(r.constraints) if not is_lin(c)); del r.constraints[qi]
check('MUTANT: one quadratic row dropped', r, wits, 'different')

# a stronger system the witnesses still satisfy: wire x pinned to its value in witness 0 AND 1 -> only
# possible if equal in both; use a row tying two wires that happen to be equal? use x = 0-row on a wire that is 0.
# Instead: add the row  x - y = 0 for two different wires x, y whose values coincide in no witness is
# rejected by the witness check, so test the witness check itself:
r = clone(base); i = linear_rows(r)[7]; a, b, c = r.constraints[i]; c[0] = (c[0][0], (c[0][1] + 1) % P)
check('MUTANT: coefficient changed (witness no longer satisfies)', r, wits, 'error')

# a stronger system that the witnesses satisfy: a new row pinning internal wire x to the same value in
# every witness (build witnesses so that this holds: make the two witnesses equal at x by using witness 0 twice)
r = clone(base); x = nfix + 20
r.constraints.append(([], [], [(x, 1), (0, (P - wits[0][x]) % P)]))
check('MUTANT: wire pinned to a constant (stronger system; one witness)', r, [wits[0]], 'different', wa=[wits[0]])

print('\nSEMANTIC SELFTEST %s (%d wrong)' % ('OK' if not fails else 'FAILED', fails))
sys.exit(1 if fails else 0)
