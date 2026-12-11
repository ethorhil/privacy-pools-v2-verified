#!/usr/bin/env python3
"""Name the wires of file B (deployed) that the semantic match leaves without a counterpart in file A (the "helper wires").
usage: match-helper-names.py A.r1cs B.r1cs B.sym --wit-a a0.wtns .. --wit-b b0.wtns ..
prints each helper wire's .sym name, and a count by name pattern (index digits replaced by #)."""
import importlib.util, os, re, sys
from collections import Counter
here = os.path.dirname(os.path.abspath(__file__))
sp = importlib.util.spec_from_file_location('sem', os.path.join(here, 'match-r1cs-semantic.py'))
sem = importlib.util.module_from_spec(sp); sp.loader.exec_module(sem)
a = sys.argv[1:]
i, j = a.index('--wit-a'), a.index('--wit-b')
ra, rb = sem.cmp.read_r1cs(a[0]), sem.cmp.read_r1cs(a[1])
names = {}
for line in open(a[2]):
    p = line.rstrip('\n').split(',', 3)
    if int(p[1]) >= 0:
        names[int(p[1])] = p[3]
ctx = {}
res = sem.analyse(ra, rb, [sem.read_wtns(x) for x in a[i + 1:j]], [sem.read_wtns(x) for x in a[j + 1:]], verbose=False, ctx=ctx)
assert res == 'equivalent', res
xb, pi = ctx['xb'], ctx['pi']
common = set(pi.values())
helpers = [w for w in range(xb.nFixed, xb.nWires) if w not in common]
pat = Counter()
for w in helpers:
    n = names.get(xb.src[w], '?')
    pat[re.sub(r'\[\d+\]', '[#]', n)] += 1
    print(w, xb.src[w], n)
print('--- %d helper wires of file B by name pattern:' % len(helpers))
for k, v in sorted(pat.items()):
    print(v, k)
