#!/usr/bin/env python3
"""Planted-difference test of match-r1cs-semantic.py on a real pair of systems: file 1 (the copy) is changed in ONE row, the
changed system still accepts all the given witnesses (so the tool does not stop at "witness does not satisfy"), and the verdict must
be DIFFERENT.  Same environment (PP_SCALE, PP_SCALE_MAX, PP_SEARCH_SECONDS) as the real run.
usage: match-r1cs-semantic-planted.py <kind> <seed> A.r1cs B.r1cs --wit-a .. --wit-b ..
kinds: drop-quad  (delete one quadratic row with a single wire on each side, e.g. a boolean constraint)
       drop-lin   (delete one linear row with at least 3 terms)
       loosen     (replace one quadratic row A*B=C by A*B=C + w - w' ... not used)"""
import importlib.util, os, random, sys
here = os.path.dirname(os.path.abspath(__file__))
sp = importlib.util.spec_from_file_location('sem', os.path.join(here, 'match-r1cs-semantic.py'))
sem = importlib.util.module_from_spec(sp); sp.loader.exec_module(sem)
cmp = sem.cmp
kind, seed = sys.argv[1], int(sys.argv[2])
a = sys.argv[3:]
ia, ib = a.index('--wit-a'), a.index('--wit-b')
ra, rb = cmp.read_r1cs(a[0]), cmp.read_r1cs(a[1])
wa = [sem.read_wtns(x) for x in a[ia + 1:ib]]; wb = [sem.read_wtns(x) for x in a[ib + 1:]]
is_lin = lambda c: not any(w for w, _ in c[0]) or not any(w for w, _ in c[1])
rnd = random.Random(seed)
if kind == 'drop-quad':
    cand = [i for i, c in enumerate(ra.constraints) if not is_lin(c) and len(c[0]) <= 2 and len(c[1]) <= 2 and len(c[2]) <= 1]
elif kind == 'drop-lin':
    cand = [i for i, c in enumerate(ra.constraints) if is_lin(c) and len(c[2]) + len(c[0]) + len(c[1]) >= 4]
else:
    sys.exit('kind?')
i = rnd.choice(cand)
print('planted: %s, row %d of file 1 (%d rows): A=%s B=%s C=%s' % (kind, i, len(ra.constraints), ra.constraints[i][0][:3], ra.constraints[i][1][:3], ra.constraints[i][2][:3]))
ra.constraints = ra.constraints[:i] + ra.constraints[i + 1:]
res = sem.analyse(ra, rb, wa, wb)
print('PLANTED RESULT: ' + res.upper())
sys.exit(0 if res == 'different' else 1)
