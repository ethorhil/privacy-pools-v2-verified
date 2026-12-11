#!/usr/bin/env python3
"""Summary table of the per-size folders match/results/final-match/transact_NxM (logs of tools/match-names-size.sh).
usage: match-names-collect.py match/results/final-match   -> prints a markdown table, exit 1 if a size is not complete"""
import os, re, sys
d = sys.argv[1]
rows, bad = [], 0
for z in sorted((x for x in os.listdir(d) if re.fullmatch(r'transact_\dx\d', x)), key=lambda x: (int(x[9]), int(x[11]))):
    def rd(f):
        p = os.path.join(d, z, f)
        return open(p, errors='replace').read() if os.path.exists(p) else ''
    n, pq, pl, s4 = rd('names.log'), rd('plant-drop-quad.log'), rd('plant-drop-lin.log'), rd('step4.log')
    res = re.findall(r'^RESULT: (.*)$', n, re.M)
    t = re.findall(r'exact check took (\d+) s', n)
    sc = re.findall(r'scale factors used on the copy side \(v_copy = scale \* v_deployed\): (\{.*\})', n)
    ctl = re.findall(r"control: (\d+) crossed-pair variants.*: Counter\((\{.*\})\)", n)
    now = re.findall(r'scale factors now: (\{.*\})', n)
    plus1 = re.findall(r"sign \+1 for classes (\[.*?\]): equivalent", n)
    fill = re.findall(r'plus (\d+) pairs unique by value', n)
    ok = (res == ['EQUIVALENT UP TO HELPER WIRES'] and 'PLANTED RESULT: DIFFERENT' in pq and 'PLANTED RESULT: DIFFERENT' in pl
          and 'snarkJS: OK!' in s4 and 'WITNESS CHECKING FINISHED SUCCESSFULLY' in s4 and ctl and "'different'" in ctl[0][1])
    bad += not ok
    rows.append('| %s | %s | %s s | %s | %s | %s | %s |' % (z[len('transact_'):], 'exact after adjustment' if ok else 'NOT CONCLUDED: ' + ' '.join(res or ['no result']),
                 t[0] if t else '?', (now[0] if now else (sc[0] if sc else '?')), ('%s/%s DIFFERENT' % (re.search(r"'different': (\d+)", ctl[0][1]).group(1), ctl[0][0])) if ctl and "'different'" in ctl[0][1] else '?',
                 ('DIFFERENT / DIFFERENT' if 'PLANTED RESULT: DIFFERENT' in pq and 'PLANTED RESULT: DIFFERENT' in pl else 'NOT BOTH'), 'OK' if 'snarkJS: OK!' in s4 else 'NO') + (' by-value fill %s' % fill[0] if fill else '') + ('; **+1 on ' + plus1[0] + '**' if plus1 else '') + ' |')
print('| size | level | exact check | scales | crossed control | planted quad / lin | step 4 | note |')
print('|---|---|---|---|---|---|---|')
print('\n'.join(rows))
sys.exit(1 if bad else 0)
